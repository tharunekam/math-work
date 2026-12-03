#!/usr/bin/env python3
"""Small independent exact checks of the finite identities in the proof.

Does not import the author's implementation. The all-r conclusions depend on
the written mathematical review; these finite checks verify its table entries
and explicit obstruction certificates, not a general positivity conjecture.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, lcm, prod
from pathlib import Path
import hashlib
import json


@lru_cache(None)
def factors(n):
    out = []
    p = 2
    while p * p <= n:
        a = 0
        while n % p == 0:
            a += 1
            n //= p
        if a:
            out.append((p, a))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)


@lru_cache(None)
def divisors(n):
    out = [1]
    for p, a in factors(n):
        out = [d * p**i for d in out for i in range(a + 1)]
    return tuple(sorted(out))


@lru_cache(None)
def mobius(n):
    fs = factors(n)
    return 0 if any(a > 1 for _, a in fs) else (-1)**len(fs)


@lru_cache(None)
def ramanujan(d, k):
    return sum(a * mobius(d // a) for a in divisors(gcd(d, k)))


@lru_cache(None)
def weighted_data(n):
    ps = [p for p in range(2, n + 1) if factors(p) == ((p, 1),)]
    return divisors(n * prod(ps)), prod(Fraction(p + 1, p) for p in ps)


def direct_moment(parts):
    ds, scale = weighted_data(sum(parts))
    return sum((Fraction(prod(ramanujan(d, k) for k in parts), d) / scale for d in ds), Fraction())


def partitions(total, count, minimum=1):
    if count == 0:
        if total == 0:
            yield ()
        return
    for first in range(minimum, total // count + 1):
        for rest in partitions(total - first, count - 1, first):
            yield (first,) + rest


def denominator(parts):
    return prod(k**m * factorial(m) for k, m in Counter(parts).items())


def direct_support_coefficient(R, degree):
    """Expand the two signed factors while tracking gcd/lcm of used parts."""
    answer = 0
    for sign in (-1, 1):
        states = {(0, 0, 1): 1}
        for a in (d for d in divisors(R) if d <= degree):
            exponent = sign * mobius(R // a)
            assert exponent in {-1, 1}
            next_states = defaultdict(int)
            for (weight, common, multiple), coefficient in states.items():
                limit = (degree - weight) // a
                if exponent == 1:
                    limit = min(limit, 1)
                for multiplicity in range(limit + 1):
                    power_coefficient = -1 if exponent == 1 and multiplicity else 1
                    new_common = gcd(common, a) if multiplicity else common
                    new_multiple = lcm(multiple, a) if multiplicity else multiple
                    next_states[weight + a * multiplicity, new_common, new_multiple] += coefficient * power_coefficient
            states = next_states
        answer += states.get((degree, 1, R), 0)
    return answer


expected_rows = {
    (7,): Fraction(1, 56),
    (2, 6): Fraction(1, 48),
    (3, 5): Fraction(1, 360),
    (4, 4): Fraction(1, 32),
    (2, 2, 5): Fraction(1, 240),
    (2, 3, 4): Fraction(1, 96),
    (3, 3, 3): Fraction(-5, 648),
    (2, 2, 2, 4): Fraction(1, 192),
    (2, 2, 3, 3): Fraction(7, 576),
    (2, 2, 2, 2, 3): Fraction(1, 4608),
    (2, 2, 2, 2, 2, 2): Fraction(1, 46080),
}
complete_patterns = {tuple(x + 1 for x in parts) for count in range(1, 7)
                     for parts in partitions(6, count)}
assert set(expected_rows) == complete_patterns
rows = []
groups = defaultdict(Fraction)
for nonones, expected in expected_rows.items():
    # Eight total cycles guarantee ones, so direct finite moments test generic rows.
    moment = direct_moment((1,) * (8 - len(nonones)) + nonones)
    value = moment / denominator(nonones)
    assert value == expected, (nonones, value, expected)
    groups[len(nonones)] += value
    rows.append({'nonones': nonones, 'direct_finite_moment': str(moment), 'coefficient': str(value)})
assert all(v > 0 for v in groups.values())
assert direct_moment((1, 3, 3, 3)) == Fraction(-5, 4)
assert direct_moment((2, 2, 2, 4)) == Fraction(-5, 3)
assert (direct_moment((2, 2, 2, 4)) - 1) / denominator((2, 2, 2, 4)) == Fraction(-1, 72)
assert direct_moment((2,) * 6) == Fraction(35, 3)
assert (direct_moment((2,) * 6) - 1) / denominator((2,) * 6) == Fraction(1, 4320)
four = list(partitions(10, 4))
assert len(four) == 9
four_values = [direct_moment(parts) / denominator(parts) for parts in four]
assert sum(four_values) == Fraction(7393, 181440)
assert sum(x for x in four_values if x < 0) == Fraction(-85, 5184)
ds, scale = weighted_data(10)
cross = Fraction()
for d in ds:
    a = sum((Fraction(ramanujan(d, i) * ramanujan(d, 4 - i), i * (4 - i)) for i in range(1, 4)), Fraction())
    b = sum((Fraction(ramanujan(d, i) * ramanujan(d, 6 - i), i * (6 - i)) for i in range(1, 6)), Fraction())
    cross += a * b / (d * scale)
assert cross == Fraction(-17, 216)
seven = {(2, 2, 2, 5): Fraction(1, 4320), (2, 2, 3, 4): Fraction(1, 1152), (2, 3, 3, 3): Fraction(-5, 3888)}
for nonones, expected in seven.items():
    assert direct_moment((1, 1) + nonones) / denominator(nonones) == expected
assert sum(seven.values()) == Fraction(-29, 155520)
support = {(105, 30): direct_support_coefficient(105, 30), (210, 33): direct_support_coefficient(210, 33)}
assert support == {(105, 30): 1, (210, 33): -2}
report = {
    'schema_version': 1, 'status': 'PASS',
    'scope': 'Independent exact finite identity checks supporting the separate ordinary universal proof review.',
    'author_implementation_imported': False, 'lean_executed': False,
    'universal_positivity_inferred_from_samples': False,
    'method': 'Unfactored finite divisor sums of arithmetic Ramanujan sums; direct factor expansion with support gcd/lcm state.',
    'complete_excess_six_patterns': rows,
    'B_s': {str(k): str(v) for k, v in sorted(groups.items())},
    'r4_correction': '-1/72', 'r6_correction': '1/4320',
    'Q_4_10': str(sum(four_values)), 'Q_4_10_partition_count': len(four),
    'Q_4_10_negative_subtotal': '-85/5184',
    'weighted_uncentered_cross_moment_4_6': str(cross),
    'excess_seven_four_nonone_coefficient': '-29/155520',
    'direct_support_group_coefficients': {str(k): v for k, v in support.items()},
}
source = Path(__file__).resolve().parent.parent / 'LOG_MOMENT_REDUCTION.md'
report['reviewed_report_sha256'] = hashlib.sha256(source.read_bytes()).hexdigest()
out = Path(__file__).with_name('EXACT_IDENTITY_RESULT.json')
out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': 'PASS', 'complete_excess_six_patterns': len(rows), 'output': str(out)}))
