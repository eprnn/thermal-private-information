#!/usr/bin/env python3
"""Replay the registered diagonal private-information chord and controls."""

from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import flint
from flint import arb, ctx, fmpq

HERE = Path(__file__).resolve().parent
DIGEST = "4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525"
ctx.prec = 256
ctx.threads = 1
LN2 = arb(2).log()
P, NU = Q(49, 100), Q(1, 100)
MEAN = Q(1, 2)
CHORD = (Q(9, 100), Q(91, 100))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def aq(value):
    return arb(fmpq(value.numerator, value.denominator))


def midpoint(value):
    return Q(value.mid().str(55, radius=False))


def enclose(value):
    if value.is_zero():
        return {"arb": "0", "lo_exact": "0", "hi_exact": "0"}
    center = midpoint(value)
    padding = Q(1, 10**47)
    lo, hi = center - padding, center + padding
    require(aq(lo) < value < aq(hi), "outward endpoint comparison failed")
    return {"arb": value.str(50), "lo_exact": str(lo), "hi_exact": str(hi)}


def entropy(spectrum):
    require(sum(spectrum).contains(1), "spectrum does not enclose trace one")
    require(all(weight.is_zero() or weight > 0 for weight in spectrum),
            "spectrum contains an uncertified signed probability")
    return -sum(weight * weight.log() for weight in spectrum if not weight.is_zero()) / LN2


def spectra(p, x):
    """Use x as excited population and retain the four Kraus environment labels."""
    eta, up, down = 1 - p, p * NU, p * (1 - NU)
    excited_at_bob = (1 - x) * up + x * (1 - down)
    receiver = (aq(1 - excited_at_bob), aq(excited_at_bob))

    # Order the no-jump pair by Kraus labels 0,2. Jumps use labels 1,3.
    a = (1 - NU) * ((1 - x) + x * eta)
    b = NU * ((1 - x) * eta + x)
    coherence_sq = NU * (1 - NU) * eta
    emit, absorb = x * down, (1 - x) * up
    determinant = a * b - coherence_sq
    require(a + b + emit + absorb == 1, "exact bath trace identity failed")
    require(determinant == x * (1 - x) * up * down, "exact bath determinant identity failed")

    large = (aq(a + b) + aq((a - b)**2 + 4 * coherence_sq).sqrt()) / 2
    small = aq(determinant) / large
    return receiver, (aq(emit), aq(absorb), small, large)


def state(p, x):
    receiver, environment = spectra(p, x)
    bob = entropy(receiver)
    eve = entropy(environment)
    return {
        "x_excited": str(x), "B_spectrum": receiver, "E_spectrum": environment,
        "S_B": bob, "S_E": eve, "I_c": bob - eve,
    }


def ensemble(label, p, occupations):
    alice = [state(p, x) for x in occupations]
    average_x = sum(occupations) / 2
    require(average_x == MEAN, "registered mean occupation changed")
    avg = state(p, average_x)

    average_bob = sum(row["S_B"] for row in alice) / 2
    average_eve = sum(row["S_E"] for row in alice) / 2
    average_ic = sum(row["I_c"] for row in alice) / 2
    chi_bob = avg["S_B"] - average_bob
    chi_eve = avg["S_E"] - average_eve
    jensen_gap = avg["I_c"] - average_ic
    holevo_gap = chi_bob - chi_eve
    require((jensen_gap - holevo_gap).contains(0), "Holevo and coherent-information gaps disagree")

    exact_zero = occupations[0] == occupations[1]
    if exact_zero:
        require(all(value.contains(0) for value in (chi_bob, chi_eve, jensen_gap, holevo_gap)),
                "identical-letter calculation does not enclose the exact zero")
        # A constant alphabet gives the same state before and after averaging.
        chi_bob = chi_eve = jensen_gap = holevo_gap = arb(0)
    elif occupations == (Q(0), Q(1)):
        require(all(row["I_c"].contains(0) for row in alice),
                "pure letters do not enclose their common exact zero coherent information")
        require((jensen_gap - avg["I_c"]).contains(0),
                "pure-basis check does not recover the mean coherent information")

    return {
        "label": label, "p": str(p), "priors": ["1/2", "1/2"],
        "letters": alice, "average": avg,
        "chi_B_bits_per_use": chi_bob, "chi_E_bits_per_use": chi_eve,
        "coherent_information_gap_bits_per_use": jensen_gap,
        "holevo_gap_bits_per_use": holevo_gap,
        "identical_letters_exact_zero": exact_zero,
    }


def serializable(value):
    if isinstance(value, arb):
        return enclose(value)
    if isinstance(value, dict):
        return {key: serializable(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [serializable(item) for item in value]
    return value


def main():
    calculated = hashlib.sha256((HERE.parent / "SPEC.md").read_bytes()).hexdigest()
    roster = (HERE.parent / "SPEC.sha256").read_text().split()[0]
    require(calculated == roster == DIGEST, "locked specification digest mismatch")

    primary = ensemble("registered chord", P, CHORD)
    anti = ensemble("antidegradable control", Q(1, 2), CHORD)
    equal = ensemble("identical-letter control", P, (MEAN, MEAN))
    pure = ensemble("pure-basis comparison", P, (Q(0), Q(1)))
    controls = [primary, anti, equal, pure]
    require(anti["holevo_gap_bits_per_use"] < 0, "antidegradable control not strictly negative")
    require(pure["holevo_gap_bits_per_use"] < 0, "pure-basis control not strictly negative")
    gap = primary["holevo_gap_bits_per_use"]
    lower = None
    if gap > 0:
        scale = 10**12
        units = (midpoint(gap) * scale).__floor__() - 1
        lower = Q(units, scale)
        require(0 < aq(lower) < gap, "positive decimal lower comparison failed")

    certificate = {
        "spec_sha256": calculated, "precision_bits": ctx.prec, "threads": ctx.threads,
        "python_flint": flint.__version__, "nu": str(NU),
        "units": "bits per counted physical use",
        "B_spectrum_order": ["ground", "excited"],
        "E_spectrum_order": ["down jump", "up jump", "small no jump", "large no jump"],
        "normalization": "Exact bath block trace identity, and all spectra enclose trace one.",
        "positive_lower_bound_exact_bits_per_use": str(lower) if lower is not None else None,
        "checks": serializable(controls),
    }
    (HERE / "CERTIFICATE.json").write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    print(f"Locked spec {calculated} | {ctx.prec}-bit Arb | python-flint {flint.__version__}")
    print(f"Equilibrium bath excitation nu={NU}. Excited input occupation is x.")
    for row in controls:
        print(f"\n{row['label']}, p={row['p']}")
        for kind, item in (("letter", row["letters"][0]), ("letter", row["letters"][1]),
                           ("mean", row["average"])):
            print(f"  {kind} x={item['x_excited']}: S(B)={item['S_B'].str(32)}, "
                  f"S(E)={item['S_E'].str(32)}, Ic={item['I_c'].str(32)}")
        for field in ("chi_B_bits_per_use", "chi_E_bits_per_use",
                      "coherent_information_gap_bits_per_use", "holevo_gap_bits_per_use"):
            print(f"  {field}: {row[field].str(45)}")
    if lower is not None:
        print(f"\nStrict certified lower bound: {units // scale}.{units % scale:012d} bits per use.")
        print("Positive registered witness. Stop the primary search.")
    else:
        print(f"\nNo certified positive primary gap: {gap.str(45)}.")


if __name__ == "__main__":
    main()
