"""Exact-rational and directed-dyadic replay of the signed O1 fixed witness."""

from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path

SPEC_DIGEST = '4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525'
BITS = 192
UNIT = 1 << BITS
TERMS = 80
BATH = Q(1, 100)
DAMPING = Q(49, 100)
CONTROL_DAMPING = Q(1, 2)
LETTERS = (Q(9, 100), Q(91, 100))
HALF = Q(1, 2)
ZERO = Q(0)
ONE = Q(1)


def lower_dyadic(value):
    scaled = value * UNIT
    return Q(scaled.numerator // scaled.denominator, UNIT)


def upper_dyadic(value):
    return -lower_dyadic(-value)


def square_root_interval(value):
    assert value >= 0
    numerator = value.numerator << (2 * BITS)
    lower = isqrt(numerator // value.denominator)
    exact = lower * lower * value.denominator == numerator
    return Q(lower, UNIT), Q(lower + (not exact), UNIT)


def rational_square_root(value):
    numerator = isqrt(value.numerator)
    denominator = isqrt(value.denominator)
    root = Q(numerator, denominator)
    assert root * root == value
    return root


def natural_log_mantissa(value):
    """Bound ln(value) on [1,2] by the positive atanh series."""
    assert 1 <= value <= 2
    t = (value - 1) / (value + 1)
    power_lower, power_upper = lower_dyadic(t), upper_dyadic(t)
    square_lower, square_upper = lower_dyadic(t * t), upper_dyadic(t * t)
    total_lower, total_upper = ZERO, ZERO
    for index in range(TERMS):
        odd = 2 * index + 1
        total_lower += lower_dyadic(power_lower / odd)
        total_upper += upper_dyadic(power_upper / odd)
        power_lower = lower_dyadic(power_lower * square_lower)
        power_upper = upper_dyadic(power_upper * square_upper)
    # The tail is at most 2*t^(2m+1)/((2m+1)*(1-t^2)), with t <= 1/3.
    first_omitted = 2 * TERMS + 1
    tail = 2 * Q(1, 3) ** first_omitted / (first_omitted * (1 - Q(1, 3) ** 2))
    return 2 * total_lower, 2 * total_upper + tail


LN2 = natural_log_mantissa(Q(2))
assert LN2[0] > 0


def binary_log(value):
    assert 0 < value <= 1
    mantissa = value
    shifts = 0
    while mantissa < 1:
        mantissa *= 2
        shifts += 1
    low, high = natural_log_mantissa(mantissa)
    return low / LN2[1] - shifts, high / LN2[0] - shifts


def entropy(spectrum):
    bounds = [ZERO, ZERO]
    for low, high in spectrum:
        assert 0 <= low <= high <= 1
        if high == 0:
            continue
        # All positive eigenvalues in the certified cases are isolated from zero.
        assert 0 < low
        negative_log_lower = max(ZERO, -binary_log(high)[1])
        negative_log_upper = -binary_log(low)[0]
        bounds[0] += low * negative_log_lower
        bounds[1] += high * negative_log_upper
    return tuple(bounds)


def kraus_column_squares(p, nu, x):
    """Columns of (I_R⊗K_i)|psi_x>, stored via their squared amplitudes."""
    k2 = 1 - p
    kraus_squares = (
        ((1 - nu, ZERO), (ZERO, (1 - nu) * k2)),
        ((ZERO, (1 - nu) * p), (ZERO, ZERO)),
        ((nu * k2, ZERO), (ZERO, nu)),
        ((ZERO, ZERO), (nu * p, ZERO)),
    )
    populations = (1 - x, x)
    return tuple(tuple(populations[ref] * kraus[sensor][ref]
                       for ref in range(2) for sensor in range(2))
                 for kraus in kraus_squares)


def off_diagonal_square(columns, row, col):
    terms = [v[row] * v[col] for v in columns if v[row] and v[col]]
    if not terms:
        return ZERO
    # Every nonzero term has the same irrational factor for this input family.
    common = terms[0]
    scale = sum(rational_square_root(term / common) for term in terms)
    return scale * scale * common


def density_spectra(p, nu, x):
    columns = kraus_column_squares(p, nu, x)
    for source in (ZERO, ONE):
        assert sum(sum(v) for v in kraus_column_squares(p, nu, source)) == 1
    diagonal = [sum(v[row] for v in columns) for row in range(4)]
    assert sum(diagonal) == 1
    for row in range(4):
        for col in range(row + 1, 4):
            if (row, col) != (0, 3):
                assert off_diagonal_square(columns, row, col) == 0
    # The unconditional receiver is the partial trace over R. The only
    # off-diagonal entries change R, hence contribute nothing to that trace.
    bob = (diagonal[0] + diagonal[2], diagonal[1] + diagonal[3])
    assert sum(bob) == 1
    # Check that the selected x really is the excited-state probability.
    assert bob[1] == (1 - p) * x + p * nu
    # Eve has the same spectrum, including zeros, as the 4×4 RB density.
    a, d = diagonal[0], diagonal[3]
    cross_squared = off_diagonal_square(columns, 0, 3)
    trace = a + d
    determinant = a * d - cross_squared
    assert determinant >= 0 and diagonal[1] + diagonal[2] + trace == 1
    if determinant == 0:
        root_lower = root_upper = trace
    else:
        root_lower, root_upper = square_root_interval(trace * trace - 4 * determinant)
    minus = ((trace - root_upper) / 2, (trace - root_lower) / 2)
    plus = ((trace + root_lower) / 2, (trace + root_upper) / 2)
    assert minus[1] < plus[0]
    polynomial = lambda z: z * z - trace * z + determinant
    assert polynomial(minus[0]) >= 0 >= polynomial(minus[1])
    assert polynomial(plus[0]) <= 0 <= polynomial(plus[1])
    eve = ((diagonal[1], diagonal[1]), (diagonal[2], diagonal[2]), minus, plus)
    ordered = sorted(eve)
    for first, second in zip(ordered, ordered[1:]):
        assert first[1] < second[0] or first == second
    return tuple((value, value) for value in bob), eve


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def average(left, right):
    return (left[0] + right[0]) / 2, (left[1] + right[1]) / 2


def interval_decimal(interval, places=16):
    scale = 10 ** places

    def to_decimal(numerator):
        sign = '-' if numerator < 0 else ''
        integer, digits = divmod(abs(numerator), scale)
        return f'{sign}{integer}.{digits:0{places}d}'

    low, high = (x * scale for x in interval)
    lower = low.numerator // low.denominator
    upper = -((-high.numerator) // high.denominator)
    return f'[{to_decimal(lower)}, {to_decimal(upper)}]'


def result(p, x):
    bob, eve = density_spectra(p, BATH, x)
    entropy_bob, entropy_eve = entropy(bob), entropy(eve)
    assert entropy_bob[1] - entropy_bob[0] < Q(1, 10**52)
    assert entropy_eve[1] - entropy_eve[0] < Q(1, 10**52)
    print(f'p={p}, x={x}')
    print('  B:', *(interval_decimal(v) for v in bob))
    print('  E:', *(interval_decimal(v) for v in sorted(eve)))
    print('  tr(B)=tr(E)=1 exactly')
    print('  S(B):', interval_decimal(entropy_bob))
    print('  S(E):', interval_decimal(entropy_eve))
    print('  Ic:', interval_decimal(subtract(entropy_bob, entropy_eve)))
    return entropy_bob, entropy_eve


def chord(left, right, central):
    chi_bob = subtract(central[0], average(left[0], right[0]))
    chi_eve = subtract(central[1], average(left[1], right[1]))
    gap = subtract(chi_bob, chi_eve)
    ic_gap = subtract(subtract(*central), average(subtract(*left), subtract(*right)))
    assert gap == ic_gap
    print('  chi_B:', interval_decimal(chi_bob))
    print('  chi_E:', interval_decimal(chi_eve))
    print('  private gap:', interval_decimal(gap))
    return gap


def main():
    spec = Path(__file__).resolve().parents[1] / 'SPEC.md'
    scope_digest = sha256(spec.read_bytes()).hexdigest()
    assert scope_digest == SPEC_DIGEST
    print(f'SPEC SHA-256: {scope_digest}')
    print(f'nu={BATH}, dyadic precision={BITS}, log terms={TERMS}')
    assert sum(LETTERS) / 2 == HALF
    for p in (DAMPING, CONTROL_DAMPING):
        left, right = (result(p, x) for x in LETTERS)
        central = result(p, HALF)
        print(f'Equal-weight diagonal chord at p={p}')
        gap = chord(left, right, central)
        if p == DAMPING:
            assert gap[0] > Q(212, 100000)
            mean_at_target = central
        else:
            assert gap[1] < 0
    print('Identical-letter control: p=49/100, x=1/2 for both letters')
    print('  chi_B=chi_E=private gap=0 exactly (the same state cancels)')
    print('Pure basis-ensemble comparison at p=49/100')
    for x in (ZERO, ONE):
        bob, eve = density_spectra(DAMPING, BATH, x)
        assert sorted(bob) == sorted(v for v in eve if v[1] > 0)
    left, right = (result(DAMPING, x) for x in (ZERO, ONE))
    gap = chord(left, right, mean_at_target)
    exact_form = subtract(*mean_at_target)
    assert gap[0] <= exact_form[0] <= exact_form[1] <= gap[1]
    print('  Ic of both pure letters vanishes exactly, so the gap equals Ic of the mean:')
    print(' ', interval_decimal(exact_form))


if __name__ == '__main__':
    main()
