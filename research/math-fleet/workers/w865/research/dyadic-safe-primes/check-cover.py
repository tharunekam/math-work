"""Replay the fixed divisors which leave only safe prime moduli."""
import json
from fractions import Fraction
from math import isqrt

period, residue = 360, 203
cover = {
    1: ([0, 1, 2], [3, 17, 3]),
    3: ([-1, 0, 1], [7, 5, 61]),
    5: ([-2, -1, 0], [11, 3, 7]),
    7: ([-2, -1, 0], [3, 37, 3]),
}

def check_factor(factor, value):
    assert factor > 1 and all(factor % d for d in range(2, isqrt(factor) + 1))
    assert pow(2, period, factor) == 1
    assert value > factor and value % factor == 0

n = 2**residue
for odd_part, (offsets, factors) in cover.items():
    assert offsets == [j for j in range(-10, 11) if n <= odd_part * 2**(residue+j) + 1 < 8*n]
    for j, factor in zip(offsets, factors, strict=True):
        check_factor(factor, odd_part * 2**(residue+j) + 1)
exceptions = [(3, 'q', 3), (11, 'p', 7), (19, 'p', 3), (27, 'q', 3)]
for d, side, factor in exceptions:
    p = 8*n-d
    q = (p-1)//4
    assert p == 4*q+1 and p % 8 == 5
    check_factor(factor, p if side == 'p' else q)
assert Fraction(1, 9) + Fraction(1, 128) < Fraction(1, 8)
assert Fraction(64, 4095) + Fraction(1, 12) < Fraction(1, 8)
assert (4*n-5) % 3 == 0 and (4*n-1) % 31 == 0
assert (residue+2) % 5 == period % 5 == 0
print(json.dumps(dict(period=period, residue=residue, small_odd_part_cases=12,
                      four_times_prime_cases=4, lower_end_factor=3,
                      left_endpoint_factor=31), sort_keys=True))
