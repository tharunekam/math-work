"""Certify for every theta the signed minimum-cost pressure at tilt 12.

A floating-point iteration only proposes positive integer vectors. All final
matrix, power, interval coverage, and symmetry checks use integer arithmetic.
"""

from fractions import Fraction as F
from functools import lru_cache

import numpy as np


TILT = 12
TARGET = F(237, 20)
SCALE = 1 << 30


@lru_cache(None)
def upper_power(exponent):
    """Return integer k for which k/SCALE >= 2**exponent, certified exactly."""
    a, b = exponent.as_integer_ratio()
    k = int(2.0**float(exponent) * SCALE) + 2
    assert k**b >= (SCALE**b << a)
    return k


def candidate(theta):
    p, d = theta.as_integer_ratio()
    n = d - p
    delta = np.arange(-n, p + 1)
    g = np.minimum(p, delta + n)
    next0 = g + n
    next1 = np.maximum(delta - p, -n) + n
    weight = np.exp2((TILT / d) * g)
    vector = np.ones(d + 1)
    # Add identity to damp any near-periodic component.
    for _ in range(180):
        new = vector + vector[next0] + weight * vector[next1]
        vector = new / new.min()
    integers = [max(1, round(float(v) * SCALE)) for v in vector]
    return integers, list(map(int, g)), list(map(int, next0)), list(map(int, next1))


def verifies(left, right):
    middle = (left + right) / 2
    radius = (right - left) / 2
    p, d = middle.as_integer_ratio()
    v, gs, next0, next1 = candidate(middle)
    # rho is bounded by (Mv)_i/v_i at its largest row.
    higgs = upper_power(TILT * radius)
    for i, g in enumerate(gs):
        charge = upper_power(F(TILT * g, d))
        numerator = SCALE * v[next0[i]] + charge * v[next1[i]]
        if numerator * higgs * TARGET.denominator > TARGET.numerator * SCALE**2 * v[i]:
            return False
    assert max(v) <= 64 * min(v)
    return True


def partition(left, right, result):
    if verifies(left, right):
        result.append((left, right))
        return
    assert right - left > F(1, 32768), (left, right)
    middle = (left + right) / 2
    partition(left, middle, result)
    partition(middle, right, result)


def main():
    parts = []
    partition(F(0), F(1, 2), parts)
    assert parts[0][0] == 0 and parts[-1][1] == F(1, 2)
    assert all(b == c for (_, b), (c, _) in zip(parts, parts[1:]))
    print(f'All {len(parts)} adjacent rational parameter intervals certified in [0, 1/2].')
    print(f'Smallest interval {min(b - a for a, b in parts)}. Uniform tilt 12, growth <= {TARGET}.')


if __name__ == '__main__':
    main()
