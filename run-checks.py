#!/usr/bin/env python3
"""Replay the numerical checks against the frozen reader or original specification."""
import argparse
import difflib
import hashlib
import json
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / "checks"
MANUSCRIPT = ROOT / "source" / "thermal-private-information.tex"
REGISTERED_DIGEST = "4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525"
MANIFEST_DIGEST = "3f2a68cc11b2d9e20d33758fbb73f611a12ff6b3844e47ab91650abb1d30bc09"
EXPECTED_ROSTER = f"{REGISTERED_DIGEST}  SPEC.md\n".encode("ascii")
FLINT_VERSION = "0.9.0"
REPLAYS = (
    ("arb-first", "replay.py", "OUTPUT.txt", "CERTIFICATE.json"),
    ("purification-replay", "replay.py", "REPLAY.txt", None),
    ("q1-interval", "replay.py", "REPLAY.log", "CERTIFICATE.json"),
    ("q1-analytic", "verify_scalar.py", "VERIFY.txt", None),
)


def fingerprint(data):
    return hashlib.sha256(data).hexdigest()


def verified_bytes(path, expected_digest):
    data = path.read_bytes()
    if fingerprint(data) != expected_digest:
        raise RuntimeError(f"SHA-256 mismatch for {path.name}")
    return data


def prepare_files(manifest, spec_digest, use_reader):
    files = {}
    for name, hashes in manifest["files"].items():
        data = verified_bytes(CHECKS / name, hashes["original_sha256"])
        if use_reader and hashes["reader_sha256"] != hashes["original_sha256"]:
            original = REGISTERED_DIGEST.encode("ascii")
            if data.count(original) != 1:
                raise RuntimeError(f"expected exactly one scope digest in {name}")
            data = data.replace(original, spec_digest.encode("ascii"))
            if fingerprint(data) != hashes["reader_sha256"]:
                raise RuntimeError(f"reader SHA-256 mismatch for {name}")
        files[name] = data
    return files


def compare(name, expected, actual):
    if expected == actual:
        return
    diff = "".join(difflib.unified_diff(
        expected.decode("utf-8").splitlines(keepends=True),
        actual.decode("utf-8", errors="replace").splitlines(keepends=True),
        fromfile="expected",
        tofile="replayed",
    ))
    raise RuntimeError(f"{name} differs from the static reference\n{diff}")


def replay(spec_path, manuscript_path):
    manifest_path = CHECKS / "REPLAY-MANIFEST.json"
    manifest = json.loads(verified_bytes(manifest_path, MANIFEST_DIGEST))
    if manifest["original_spec_sha256"] != REGISTERED_DIGEST:
        raise RuntimeError("manifest does not name the original registered SHA-256")
    use_reader = spec_path is None
    if use_reader:
        spec_path = CHECKS / "READER-SPEC.md"
        spec_digest = manifest["reader_spec_sha256"]
    else:
        spec_digest = REGISTERED_DIGEST
    spec = verified_bytes(spec_path, spec_digest)
    files = prepare_files(manifest, spec_digest, use_reader)
    roster = (CHECKS / "SPEC.sha256").read_bytes()
    if roster != EXPECTED_ROSTER:
        raise RuntimeError("package digest roster does not match the original registration")
    try:
        installed_version = version("python-flint")
    except PackageNotFoundError as error:
        raise RuntimeError(f"install python-flint {FLINT_VERSION} via checks/requirements.txt") from error
    if installed_version != FLINT_VERSION:
        raise RuntimeError(f"python-flint {FLINT_VERSION} is required (found {installed_version})")

    artifacts = {}
    with tempfile.TemporaryDirectory(prefix="thermal-private-info-") as scratch:
        work = Path(scratch)
        (work / "SPEC.md").write_bytes(spec)
        (work / "SPEC.sha256").write_text(f"{spec_digest}  SPEC.md\n", encoding="ascii")
        for directory, script, output, certificate in REPLAYS:
            actual_dir = work / directory
            actual_dir.mkdir()
            (actual_dir / script).write_bytes(files[f"{directory}/{script}"])
            # Ignore PYTHONOPTIMIZE. The rational verifiers require assertions.
            result = subprocess.run(
                [sys.executable, "-E", script],
                cwd=actual_dir,
                capture_output=True,
            )
            if result.returncode or result.stderr:
                error_output = result.stderr.decode("utf-8", errors="replace").strip()
                raise RuntimeError(f"{directory} exited {result.returncode} with stderr:\n{error_output}")
            output_name = f"{directory}/{output}"
            artifacts[output_name] = result.stdout
            compare(output_name, files[output_name], artifacts[output_name])
            if certificate is not None:
                certificate_name = f"{directory}/{certificate}"
                artifacts[certificate_name] = (actual_dir / certificate).read_bytes()
                compare(certificate_name, files[certificate_name], artifacts[certificate_name])
            print(f"{directory}: matched stdout" + (" and certificate" if certificate else ""))


    if manuscript_path is None:
        manuscript_path = MANUSCRIPT if MANUSCRIPT.is_file() else CHECKS / "PRINTED-BOUNDS.tex"
    verifier = runpy.run_path(str(CHECKS / "check_printed.py"))
    verifier["verify"](manuscript_path.read_text(encoding="utf-8"), artifacts)
    print(f"{manuscript_path.name}: certified printed values and exact interval coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, help="replay against the original registered SPEC.md")
    parser.add_argument("--manuscript", type=Path, help="check the printed values in this TeX source")
    args = parser.parse_args()
    try:
        replay(args.spec, args.manuscript)
    except (OSError, RuntimeError, ValueError) as error:
        parser.exit(1, f"Replay failed: {error}\n")
    print("All four registered checks reproduced.")


if __name__ == "__main__":
    main()
