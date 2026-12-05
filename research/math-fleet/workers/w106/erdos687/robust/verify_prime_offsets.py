"""Replay the finite row-cap examples with Python's standard library."""

from fractions import Fraction
from itertools import product
import json
from math import gcd, isqrt, prod


def primes_to(limit):
    return [
        n for n in range(2, limit + 1)
        if all(n % k for k in range(2, isqrt(n) + 1))
    ]


def candidates(x, window, scales, exceptional):
    offsets = []
    for scale in scales:
        rest = scale
        assert rest > 0
        for p in exceptional:
            while rest % p == 0:
                rest //= p
        assert rest == 1
        offsets += [scale * q for q in primes_to(window // scale) if q > x]
    assert len(offsets) == len(set(offsets))
    return sorted(offsets)


def exact_rows(offsets, exceptional):
    return {
        p: max(sum(t % p == r for t in offsets) for r in range(1, p))
        for p in exceptional
    }


def row_lower_bound(offsets, exceptional):
    return len(offsets) - sum(exact_rows(offsets, exceptional).values())


def rational_bt_cap(limit, p):
    assert limit > p
    v = Fraction(limit - p, limit + p)
    # log(limit/p) = 2 atanh(v). The positive truncation bounds it from below.
    log_lower = 2 * sum(v**k / k for k in range(1, 24, 2))
    quotient = Fraction(2 * limit, p - 1) / log_lower
    return quotient.numerator // quotient.denominator


def joint_example():
    x, window = 7, 39
    exceptional = [3, 5, 7]
    prime_set = primes_to(x)
    period = prod(prime_set)
    scales = [1, 3]
    sets = [candidates(x, window, [g], exceptional) for g in scales]
    all_offsets = candidates(x, window, scales, exceptional)
    component_bounds = [row_lower_bound(offsets, exceptional) for offsets in sets]
    joint_bound = row_lower_bound(all_offsets, exceptional)
    # Nonzero residues for all exceptional rows and zero for each aligned row.
    centres = [
        c for c in range(period)
        if [p for p in prime_set if c % p] == exceptional
    ]
    values = [sum(gcd(c + t, period) == 1 for t in all_offsets) for c in centres]
    assert len(centres) == prod(p - 1 for p in exceptional)
    assert component_bounds == [0, 0] and joint_bound == 1
    assert min(values) >= joint_bound
    # Check every CRT assignment independently by enumerating forbidden rows.
    row_counts = [
        sum(all(t % p != r for p, r in zip(exceptional, rows)) for t in all_offsets)
        for rows in product(*(range(1, p) for p in exceptional))
    ]
    assert sorted(values) == sorted(row_counts)
    return dict(x=x, H=window, exceptional=exceptional, scales=scales,
                offsets_by_scale=sets, bounds_by_scale=component_bounds,
                joint_maxima=exact_rows(all_offsets, exceptional),
                joint_lower=joint_bound, centres_checked=len(centres),
                observed_minimum=min(values), minimal_centre=centres[values.index(min(values))])


def scaled_bt_example():
    x, window, scale = 100, 1000, 2
    exceptional = [2, 83, 89, 97]
    prime_set = primes_to(x)
    period = prod(prime_set)
    centre = prod(p for p in prime_set if p not in exceptional)
    assert [p for p in prime_set if centre % p] == exceptional
    offsets = candidates(x, window, [scale], exceptional)
    caps = {p: rational_bt_cap(window // scale, p) for p in exceptional if scale % p}
    exact = exact_rows(offsets, exceptional)
    assert exact[2] == 0
    assert all(exact[p] <= caps[p] for p in caps)
    lower = len(offsets) - sum(caps.values())
    survivors = sum(gcd(centre + t, period) == 1 for t in offsets)
    assert 0 < lower <= row_lower_bound(offsets, exceptional) <= survivors
    ordinary = candidates(x, window, [1], exceptional)
    assert all(gcd(centre + t, period) > 1 for t in ordinary)
    return dict(x=x, H=window, g=scale, exceptional=exceptional, candidates=len(offsets),
                rational_BT_caps=caps, certified_uniform_minimum=lower, exact_row_maxima=exact,
                exact_uniform_row_bound=row_lower_bound(offsets, exceptional),
                survivors_at_chosen_centre=survivors, unscaled_survivors_at_chosen_centre=0)


if __name__ == "__main__":
    print(json.dumps({"joint": joint_example(), "scaled": scaled_bt_example()}, indent=2))
