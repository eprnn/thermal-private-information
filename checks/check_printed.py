"""Check the printed values against the certified replay using exact rationals."""
from fractions import Fraction as Q
import json
import re


DECIMAL = r"-?\d+\.\d+"
MATH_DECIMAL = r"\\\((" + DECIMAL + r")\\\)"
NUMBER = r"-?\d+(?:\.\d+|/\d+)?"
GAP_FIELD = "holevo_gap_bits_per_use"


def require(condition, label):
    if not condition:
        raise RuntimeError(f"Printed numerical claims: {label}")


def unique(pattern, source, label):
    matches = re.findall(pattern, source, flags=re.DOTALL)
    require(len(matches) == 1, f"expected one {label}, found {len(matches)}")
    return matches[0]


def rows(source, label, width):
    table = unique(r"\\begin\{table\}((?:(?!\\end\{table\}).)*\\label\{"
                   + re.escape(label) + r"\}(?:(?!\\end\{table\}).)*)\\end\{table\}",
                   source, label)
    fields = [r"\\\((" + NUMBER + r")\\\)"] * width
    data = re.findall(r"\s*&\s*".join(fields) + r"\s*\\\\", table)
    return data, table


def exact(interval):
    return Q(interval["lo_exact"]), Q(interval["hi_exact"])


def strict_inside(interval, lower, upper, label):
    lo, hi = interval
    require(Q(lower) < lo <= hi < Q(upper), f"{label} is outside the printed interval")


def decimal_unit(value):
    _, point, places = value.partition(".")
    require(bool(point and places), f"expected a decimal, got {value}")
    return Q(1, 10 ** len(places))


def nearest(interval, value, label):
    half_unit = decimal_unit(value) / 2
    strict_inside(interval, Q(value) - half_unit, Q(value) + half_unit,
                  f"{label} is not certified to round to {value}")


def check_private(source, certificate, rational_output):
    records = {row["label"]: row for row in certificate["checks"]}
    primary = records["registered chord"]
    half_damping = records["antidegradable control"]
    witness_rows, _ = rows(source, "tab:witness", 4)
    inputs = [*primary["letters"], primary["average"]]
    require(len(witness_rows) == len(inputs), "Table 1 does not have three numeric rows")
    for (x, *displayed), certified in zip(witness_rows, inputs):
        require(Q(x) == Q(certified["x_excited"]), f"Table 1 population {x} mismatch")
        for value, key in zip(displayed, ("S_B", "S_E", "I_c")):
            nearest(exact(certified[key]), value, f"Table 1 x={x}, {key}")

    abstract_floor = unique(r"private information greater than\s+" + MATH_DECIMAL,
                            source, "abstract private-information floor")
    theorem_floor = unique(r"P\^\{\(1\)\}>\s*(" + DECIMAL + r")",
                           source, "theorem private-information floor")
    lower, upper = unique(r"lies strictly between the rational decimals\s+"
                          + MATH_DECIMAL + r"\s+and\s+" + MATH_DECIMAL,
                          source, "private-information interval")
    control_p, control_lo, control_hi = unique(
        r"With \\\(" + "p=(" + NUMBER + r")\\\)[^.]*?the gap lies between\s+"
        + MATH_DECIMAL + r"\s+and\s+" + MATH_DECIMAL,
        source, "half-damping interval")
    require(Q(control_p) == Q(half_damping["p"]), "half-damping control parameter mismatch")
    bounds = [(lower, upper), (control_lo, control_hi)]
    arbs = [exact(item[GAP_FIELD]) for item in (primary, half_damping)]
    rational = re.findall(r"^  private gap: \[(" + DECIMAL + r"), (" + DECIMAL + r")\]$",
                          rational_output, re.MULTILINE)
    require(len(rational) == 3, "expected primary, half-damping and pure-basis rational gaps")
    for index, (arb, (lo, hi)) in enumerate(zip(arbs, bounds)):
        strict_inside(arb, lo, hi, f"Arb gap {index + 1}")
        strict_inside(tuple(map(Q, rational[index])), lo, hi, f"rational gap {index + 1}")
    require(Q(theorem_floor) == Q(lower) == Q("0.0021217371697"),
            "theorem and witness must retain the main lower bound 0.0021217371697")
    for label, floor in (("abstract", abstract_floor), ("theorem", theorem_floor)):
        require(0 < Q(floor) < min(arbs[0][0], Q(rational[0][0])),
                f"{label} private-information lower bound is not strict")

    first_chord = rational_output.split("Equal-weight diagonal chord at p=49/100", 1)[1]
    first_chord = first_chord.split("private gap:", 1)[0]
    for label in ("Bob", "Eve"):
        value = unique(label + r"'s(?: Holevo information)?(?: is)? about\s+" + MATH_DECIMAL,
                       source, f"{label} Holevo approximation")
        key = "chi_B_bits_per_use" if label == "Bob" else "chi_E_bits_per_use"
        nearest(exact(primary[key]), value, f"{label} Holevo information")
        rational_key = "chi_B" if label == "Bob" else "chi_E"
        interval = unique(rational_key + r": \[(" + DECIMAL + r"), (" + DECIMAL + r")\]",
                          first_chord, f"rational {label} Holevo interval")
        nearest(tuple(map(Q, interval)), value, f"rational {label} Holevo information")

    identical = records["identical-letter control"]
    require(identical["identical_letters_exact_zero"]
            and all(exact(identical[key]) == (0, 0) for key in
                    (GAP_FIELD, "chi_B_bits_per_use", "chi_E_bits_per_use"))
            and "chi_B=chi_E=private gap=0 exactly" in rational_output,
            "identical-letter control must give exact zero")
    pure = records["pure-basis comparison"]
    require(exact(pure[GAP_FIELD]) == exact(primary["average"]["I_c"])
            and all(lo <= 0 <= hi for lo, hi in (exact(letter["I_c"]) for letter in pure["letters"]))
            and "Ic of both pure letters vanishes exactly" in rational_output
            and exact(pure[GAP_FIELD])[1] < 0 and Q(rational[2][1]) < 0,
            "pure-basis control must equal the negative coherent information of the mean")


def check_full_ball(source, certificate):
    printed_rows, table = rows(source, "tab:floor", 3)
    certified = certificate["certified_intervals"]
    require(not certificate["unresolved_intervals"]
            and len(printed_rows) == len(certified) == 4, "incomplete Table 2 partition")
    threshold = Q(unique(r"All four exceed\s+\\\((" + NUMBER + r")\\\)",
                         table, "Table 2 common floor"))
    require(threshold == Q(certificate["strict_integral_lower_nats_exact"]),
            "Table 2 common floor differs from the certificate")
    domain_lo, domain_hi = map(Q, certificate["receiver_determinant_domain"])
    previous = domain_lo
    for (lo, hi, floor), (cert_lo, cert_hi, _depth, ball) in zip(printed_rows, certified):
        require(previous == Q(lo) == Q(cert_lo) < Q(hi) == Q(cert_hi),
                f"Table 2 interval [{lo}, {hi}] does not match contiguous coverage")
        previous = Q(hi)
        center, radius = unique(r"\[(" + DECIMAL + r") \+/- ([\d.e+-]+)\]", ball,
                                "certified integral ball")
        lo_bound = Q(center) - Q(radius)
        hi_bound = Q(center) + Q(radius)
        require(threshold < Q(floor) < lo_bound <= hi_bound < Q(floor) + decimal_unit(floor),
                f"Table 2 floor {floor} on [{lo}, {hi}] is not a certified downward rounding")
    require(previous == domain_hi, "Table 2 does not reach the full domain endpoint")
    delta_lo, delta_hi = map(Q, certificate["delta_domain"])
    bits_denominator = unique(r"\\frac\{\\det\\rho\}\{(\d+)\\ln 2\}",
                              source, "theorem entropy coefficient")
    nats_denominator = unique(r"\\delta/(\d+)", source, "nats entropy coefficient")
    expected = Q(certificate["strict_S_E_minus_S_B_lower_nats_coefficient_of_delta"])
    require(delta_lo == 0 < delta_hi and threshold / delta_hi == expected
            == 1 / Q(bits_denominator) == 1 / Q(nats_denominator),
            "theorem scaling of the integral floor does not match the certificate")


def verify(source, artifacts):
    check_private(source, json.loads(artifacts["arb-first/CERTIFICATE.json"]),
                  artifacts["purification-replay/REPLAY.txt"].decode("utf-8"))
    check_full_ball(source, json.loads(artifacts["q1-interval/CERTIFICATE.json"]))
