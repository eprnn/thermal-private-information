"""Verify the scalar entropy inequality using rational interval bounds."""

from fractions import Fraction as Q
from math import isqrt


P = Q(49, 100)
NU = Q(1, 100)
ETA = 1 - P
A = P**2 * NU * (1 - NU)
B = P * NU * (1 - NU)
KAPPA = 1 - 2 * P + 2 * A
LOG_TERMS = 16
SQRT_DENOMINATOR = 10**8


def log_unit_interval(z):
    """Bounds for log(z), for 1 <= z <= 2."""
    assert 1 <= z <= 2
    y = (z - 1) / (z + 1)
    y_squared = y**2
    power = y
    lower = Q(0)
    for k in range(LOG_TERMS):
        lower += 2 * power / (2 * k + 1)
        power *= y_squared
    remainder = 2 * power / ((2 * LOG_TERMS + 1) * (1 - y_squared))
    return lower, lower + remainder


LOG2_LOWER, LOG2_UPPER = log_unit_interval(Q(2))


def log_at_least_one(z):
    """Bounds for log(z), reducing z by powers of two."""
    assert z >= 1
    exponent = 0
    while z > 2:
        z /= 2
        exponent += 1
    lower, upper = log_unit_interval(z)
    return lower + exponent * LOG2_LOWER, upper + exponent * LOG2_UPPER


def sqrt_upper(z):
    """Ceiling of the square root on a fixed rational denominator."""
    scale = SQRT_DENOMINATOR
    root = isqrt(z.numerator * scale**2 // z.denominator)
    if Q(root, scale) ** 2 < z:
        root += 1
    return Q(root, scale)


def interval_bound(lo, hi):
    """Lower bound for the entropy margin divided by the small eigenvalue."""
    assert B <= lo < hi <= Q(1, 4)
    delta_upper = min(Q(1, 4), (hi - B) / ETA)
    epsilon_upper = min(A / ETA * (1 - B / hi), A / (4 * lo))
    assert 0 < epsilon_upper < Q(2, 3)
    determinant_lower = lo - KAPPA * delta_upper - epsilon_upper
    assert 0 < determinant_lower < Q(1, 4)
    r_upper = sqrt_upper(1 - 4 * determinant_lower)
    assert 0 < r_upper < 1 and r_upper**2 >= 1 - 4 * determinant_lower
    derivative_upper = log_at_least_one((1 + r_upper) / (1 - r_upper))[1] / r_upper
    slope = KAPPA / (A * (1 - epsilon_upper)) - 2
    assert slope > 0
    multiplier_upper = 1 + hi * slope
    negative_log_lower = log_at_least_one(1 / epsilon_upper)[0]
    return (negative_log_lower + 1 - epsilon_upper - LOG2_UPPER -
            derivative_upper * multiplier_upper)


def main():
    endpoints = [B] + [Q(i, 1000) for i in range(5, 251)]
    lower_bound = Q(1, 100)
    smallest = min(interval_bound(lo, hi) for lo, hi in zip(endpoints, endpoints[1:]))
    assert smallest > lower_bound
    reported_floor = smallest.numerator * 10**6 // smallest.denominator
    assert smallest > Q(reported_floor, 10**6)
    print(f"Intervals: {len(endpoints) - 1}, covering [{B}, 1/4].")
    print(f"Least certified rational margin exceeds {reported_floor}/1000000 nats.")
    print(f"Uniform scalar margin > {lower_bound} nats in the entropy comparison.")


if __name__ == "__main__":
    main()
