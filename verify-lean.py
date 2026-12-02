#!/usr/bin/env python3
"""Replay the six pinned thermal-qubit Lean modules and audit their headline claims."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

TOOLCHAIN = "leanprover/lean4:v4.24.0"
LEAN_COMMIT = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MATHLIB_COMMIT = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
MODULES = (
    "PrivacyChannel", "PrivacyEntropyIntegral", "PrivacyReduction",
    "PrivacySpectra", "PrivacyWitness", "PrivacyPhysical",
)
PROJECT_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPORTS = (
    "PrivacyChannel.kraus_eq_registered",
    "PrivacyChannel.kraus_tracePreserving",
    "PrivacyChannel.receiver_pencil",
    "PrivacyChannel.environment_pencil",
    "PrivacyEntropyIntegral.entropy_sub_eq_integral",
    "PrivacyEntropyIntegral.entropy_sub_eq_integral_of_factorizations",
    "PrivacyReduction.registered_integral_lower",
    "PrivacyReduction.registered_entropy_gap_lower",
    "PrivacySpectra.registered_boundary_spectra_entropy",
    "PrivacyWitness.physicalPrivateGap_gt_00212",
    "PrivacyPhysical.density_coordinates",
    "PrivacyPhysical.entropy_gap_integral",
    "PrivacyPhysical.mixed_coherentInformation_lt",
    "PrivacyPhysical.maximum_coherentInformation_eq_zero",
    "PrivacyPhysical.fixed_point_witness",
    "verifiedWitnessType",
    "verifiedMixedBoundType",
    "verifiedAssembledType",
)
REPORT = """\
import PrivacyPhysical

set_option autoImplicit false
open PrivacyChannel PrivacyPhysical

-- The witness bound is unconditional and expressed in bits.
theorem verifiedWitnessType :
    (212 / 100000 : ℝ) < PrivacyWitness.physicalPrivateGap (9 / 100) (91 / 100) :=
  PrivacyWitness.physicalPrivateGap_gt_00212

-- Coherent information here is in nats. The four scalar floor premises remain explicit.
theorem verifiedMixedBoundType :
    ∀ (_floors : PrivacyReduction.FourIntegralFloors) (x : ℝ) (c : ℂ),
      IsDensity (state x c) → 0 < inputDet x c →
      coherentInformation (state x c) < -(inputDet x c / 1000) :=
  fun floors _ _ => PrivacyPhysical.mixed_coherentInformation_lt floors

theorem verifiedAssembledType :
    PrivacyReduction.FourIntegralFloors →
      ((∀ ρ : QMatrix, IsDensity ρ → coherentInformation ρ ≤ 0) ∧
        ∃ ρ : QMatrix, IsDensity ρ ∧ coherentInformation ρ = 0) ∧
      (212 / 100000 : ℝ) < PrivacyWitness.physicalPrivateGap (9 / 100) (91 / 100) :=
  PrivacyPhysical.fixed_point_witness

#print PrivacyReduction.FourIntegralFloors
#print PrivacyPhysical.coherentInformation
#print PrivacyWitness.physicalPrivateGap
#check verifiedWitnessType
#check verifiedMixedBoundType
#check verifiedAssembledType
""" + "".join(f"#print axioms {name}\n" for name in EXPORTS)

AXIOM_LINE = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)
TOKEN = re.compile(r'/\-|-\/|--|"(?:[^"\\]|\\.)*"|[\w][\w\']*|\S', re.DOTALL)
FORBIDDEN = {
    "sorry", "sorryAx", "admit", "axiom", "unsafe", "native_decide", "ofReduceBool",
    "reduceBool", "implemented_by", "extern", "run_tac", "run_cmd", "elab",
    "elab_rules", "macro", "macro_rules", "initialize", "builtin_initialize",
}
ALLOWED_HASH_FORMS = {"check", "print", "[", "v"}
COMMENT_DELIMITER = re.compile(r"/-|-/")
ALLOWED_OPTIONS = {"autoImplicit", "maxHeartbeats", "maxRecDepth"}


def source_tokens(source):
    """Skip comments, including nested block comments, and preserve other tokens."""
    pos, depth = 0, 0
    while pos < len(source):
        if depth:
            # Comment contents can contain quotes and line comments as plain text.
            delimiter = COMMENT_DELIMITER.search(source, pos)
            if delimiter is None:
                raise ValueError("unclosed block comment")
            pos = delimiter.end()
            depth += 1 if delimiter[0] == "/-" else -1
            continue
        match = TOKEN.search(source, pos)
        if match is None:
            break
        token = match[0]
        pos = match.end()
        if token == "/-":
            depth = 1
        elif token == "--":
            newline = source.find("\n", pos)
            pos = len(source) if newline == -1 else newline + 1
        else:
            yield token
    if depth:
        raise ValueError("unclosed block comment")


def inspect_source(path):
    tokens = list(source_tokens(path.read_text(encoding="utf-8")))
    for index, token in enumerate(tokens):
        if token in FORBIDDEN:
            raise ValueError(f"{path.name}: disallowed proof token {token!r}")
        following = tokens[index + 1] if index + 1 < len(tokens) else None
        if token == "#" and following not in ALLOWED_HASH_FORMS:
            raise ValueError(f"{path.name}: unexpected # command")
        if token == "set_option" and following not in ALLOWED_OPTIONS:
            raise ValueError(f"{path.name}: unexpected Lean option")
        if token == "import" and following not in (*MODULES, "Mathlib"):
            raise ValueError(f"{path.name}: unexpected dependency {following!r}")


def checked_output(args, cwd, env):
    result = subprocess.run(
        args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, check=False,
    )
    if result.returncode:
        raise ValueError(f"command failed ({result.returncode}): {' '.join(map(str, args))}\n{result.stdout}")
    return result.stdout.strip()


def audit_axiom_output(output, required=()):
    declarations = {}
    for match in AXIOM_LINE.finditer(output):
        name, dependencies = match.groups()
        axioms = set(axiom.strip() for axiom in dependencies.split(",")) if dependencies else set()
        if unexpected := axioms - ALLOWED_AXIOMS:
            raise ValueError(f"{name}: disallowed axioms {', '.join(sorted(unexpected))}")
        declarations[name] = axioms
    if missing := set(required) - declarations.keys():
        raise ValueError(f"missing Lean axiom reports: {', '.join(sorted(missing))}")
    return declarations


def check_dependencies(project, packages, env):
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest["packagesDir"] != ".lake/packages":
        raise ValueError("unexpected Lake package directory")
    pins = {}
    for package in manifest["packages"]:
        name, revision = package["name"], package["rev"]
        if not re.fullmatch(r"[a-zA-Z0-9_]+", name) or not re.fullmatch(r"[a-f0-9]{40}", revision):
            raise ValueError(f"invalid package pin: {name} at {revision}")
        if package["type"] != "git" or name in pins:
            raise ValueError(f"unexpected dependency specification: {name}")
        checkout = packages / name
        actual = checked_output(["git", "rev-parse", "HEAD"], checkout, env)
        if actual != revision:
            raise ValueError(f"{name}: locked at {revision}, found {actual}")
        status = checked_output(["git", "status", "--porcelain", "--untracked-files=no"], checkout, env)
        if status:
            raise ValueError(f"{name}: tracked dependency files have local changes")
        pins[name] = revision
    if pins.get("mathlib") != MATHLIB_COMMIT:
        raise ValueError("unexpected Mathlib revision")
    return pins


def replay(project, packages, lake):
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "LAKE_LEAN"):
        env.pop(name, None)
    if not packages.is_dir():
        raise ValueError("missing Lake dependencies; see README.md for setup")
    names = (*PROJECT_FILES, *(f"{name}.lean" for name in MODULES))
    expected = {f"{name}.lean" for name in MODULES}
    found = {path.name for path in project.glob("*.lean")}
    if found != expected:
        raise ValueError(f"first-party module mismatch; missing={sorted(expected - found)}, extra={sorted(found - expected)}")

    with tempfile.TemporaryDirectory(prefix="thermal-private-lean-") as directory:
        work = Path(directory)
        for name in names:
            shutil.copyfile(project / name, work / name)
        if (work / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
            raise ValueError("unexpected Lean toolchain pin")
        for module in MODULES:
            inspect_source(work / f"{module}.lean")
        pins = check_dependencies(work, packages, env)

        build = work / ".lake" / "build" / "lib" / "lean"
        build.mkdir(parents=True)
        (work / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
        lean = [lake, "env", "lean"]
        version = checked_output([*lean, "--version"], work, env)
        if "version 4.24.0," not in version or f"commit {LEAN_COMMIT}," not in version:
            raise ValueError(f"unexpected Lean toolchain: {version}")
        print(version, flush=True)
        for name, revision in pins.items():
            print(f"dependency {name} {revision}")
        for name in names:
            print(f"sha256 {hashlib.sha256((work / name).read_bytes()).hexdigest()}  {name}")

        strict_lean = [*lean, "--trust=0", "-DwarningAsError=true", "-j1"]
        for module in MODULES:
            print(f"Rebuilding {module}", flush=True)
            out = checked_output(
                [*strict_lean, "-o", str(build / f"{module}.olean"), f"{module}.lean"],
                work, env,
            )
            audit_axiom_output(out)

        (work / "ReplayAxiomReport.lean").write_text(REPORT, encoding="utf-8")
        output = checked_output([*strict_lean, "ReplayAxiomReport.lean"], work, env)
        audit_axiom_output(output, EXPORTS)
        print(output)
        print("PASS: six modules rebuilt, literal types checked, and listed axiom sets audited.")
        print("Scope: the zero-maximum theorem assumes the four scalar floors; the witness bound is unconditional.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="directory containing the pinned Lean sources")
    parser.add_argument("--packages", type=Path, help="existing locked .lake/packages directory")
    parser.add_argument("--lake", default="lake", help="Lake executable (default: lake on PATH)")
    args = parser.parse_args()
    project = args.project.resolve()
    packages = (args.packages or project / ".lake" / "packages").resolve()
    lake = shutil.which(args.lake)
    if lake is None:
        parser.exit(1, f"Lean replay failed: Lake executable not found: {args.lake}\n")
    try:
        replay(project, packages, os.path.abspath(lake))
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Lean replay failed: {error}\n")


if __name__ == "__main__":
    main()
