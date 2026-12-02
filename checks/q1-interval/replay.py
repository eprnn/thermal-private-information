#!/usr/bin/env python3
"""Certify a continuum integral lower bound at the one locked channel."""
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import time

from flint import acb, acb_mat, arb, ctx, fmpq
import flint

HERE = Path(__file__).resolve().parent
DIGEST = "4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525"
P, NU = Q(49, 100), Q(1, 100)
ETA, DOWN, UP = 1 - P, P * (1 - NU), P * NU
DET_MIN, DET_MAX = P * NU * (1 - NU), Q(1, 4)
MAX_BOXES, MAX_DEPTH = 16384, 20
K = DOWN * UP
A = ETA**2 - DOWN**2 - UP**2
T = Q(1, 4)
SPLIT = K / A
LOWER = Q(1, 4000)  # Integral in nats at T, before scaling by delta/T.
ctx.prec = 256
ctx.threads = 1


def aq(q):
    q = Q(q)
    return arb(fmpq(q.numerator, q.denominator))


def xlogx(z):
    if z.is_zero():
        return acb(0)
    if not (z.real > 0 or not z.imag.contains(0)):
        raise ValueError("uncertified logarithm branch")
    result = z * z.log()
    if not result.is_finite():
        raise ValueError("nonfinite antiderivative")
    return result


@lru_cache(maxsize=None)
def integrals(d):
    """Enclose the positive and negative signed halves at exact d."""
    c, z = aq(d - A * T), aq(K * T)
    # Characteristic polynomial lambda^3 - lambda^2 + c lambda - z.
    numerator = acb_mat([[0, 0, z], [1, 0, -c], [0, 1, 1]]).eig(multiple=True)
    if len(numerator) != 3 or not all(root.is_finite() for root in numerator):
        raise ValueError("uncertified cubic roots")
    small = (1 - aq(1 - 4 * d).sqrt()) / 2
    denominator = [acb(0), acb(small), acb(1 - small)]

    def primitive(u):
        numer = sum(xlogx(root + u) for root in numerator)
        denom = sum(xlogx(root + u) for root in denominator)
        return (numer - denom).real

    at_split = primitive(aq(SPLIT))
    return at_split - primitive(arb(0)), -at_split


def main():
    calculated = hashlib.sha256((HERE.parent / "SPEC.md").read_bytes()).hexdigest()
    roster = (HERE.parent / "SPEC.sha256").read_text().split()[0]
    if calculated != DIGEST or roster != DIGEST:
        raise ArithmeticError("locked specification digest mismatch")
    if not (0 < DET_MIN < DET_MAX and A > 0 and K > 0 and SPLIT > A * T > 0):
        raise ArithmeticError("invalid rational parameter preconditions")
    start = time.monotonic()
    certified = []
    uncertain = []
    stack = [(DET_MIN, DET_MAX, 0)]
    visited = 0

    while stack and visited < MAX_BOXES and time.monotonic() - start < 660:
        lo, hi, depth = stack.pop()
        visited += 1
        reason = "target lower bound not certified"
        try:
            candidate = integrals(hi)[0] + integrals(lo)[1]
            if candidate > aq(LOWER):
                certified.append([str(lo), str(hi), depth, candidate.str(36)])
                continue
        except ValueError as error:
            reason = str(error)

        if depth == MAX_DEPTH or visited + len(stack) + 2 > MAX_BOXES:
            uncertain.append([str(lo), str(hi), depth, reason])
            continue
        mid = (lo + hi) / 2
        stack.extend([(mid, hi, depth + 1), (lo, mid, depth + 1)])

    uncertain.extend([str(lo), str(hi), depth, "not visited"] for lo, hi, depth in stack)
    regions = sorted((Q(lo), Q(hi)) for lo, hi, *_ in certified + uncertain)
    if (regions[0][0] != DET_MIN or regions[-1][1] != DET_MAX or
            any(hi != next_lo for (_, hi), (next_lo, _) in zip(regions, regions[1:]))):
        raise ArithmeticError("certificate regions do not partition the determinant interval")
    complete = not uncertain
    result = {
        "spec_sha256": calculated,
        "python_flint": flint.__version__,
        "precision_bits": ctx.prec,
        "threads": ctx.threads,
        "max_boxes": MAX_BOXES,
        "visited_boxes_including_parents": visited,
        "max_depth": MAX_DEPTH,
        "deepest_final_region": max(row[2] for row in certified + uncertain),
        "receiver_determinant_domain": [str(DET_MIN), str(DET_MAX)],
        "delta_domain": ["0", str(T)],
        "split_u": str(SPLIT),
        "strict_integral_lower_nats_exact": str(LOWER) if complete else None,
        "strict_S_E_minus_S_B_lower_nats_coefficient_of_delta": str(LOWER / T) if complete else None,
        "certified_intervals": certified,
        "unresolved_intervals": uncertain,
    }
    (HERE / "CERTIFICATE.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Locked spec {calculated} | {ctx.prec}-bit Arb/Acb | python-flint {flint.__version__}")
    print(f"Visited {visited} boxes | {len(certified)} certified | {len(uncertain)} unresolved")
    print(f"Maximum final depth {result['deepest_final_region']}")
    if not complete:
        print("Coverage incomplete. No global bound certified.", file=sys.stderr)
        return 1
    print(f"Continuum certified: S(E)-S(B) > {LOWER/T} det(rho) nats for mixed inputs.")
    print("Pure inputs attain Ic=0 by Stinespring.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
