"""Exact numerical certificate for the 167772161 closed-configuration argument.

The arithmetic is independent of the published phantom searches. The mathematical
reductions supplying the finite sums are recorded in the accompanying argument.
"""

from fractions import Fraction as F
from itertools import combinations
from math import prod


Z = 167_772_161
GAP_DEN = 17_645_000_000
STEM = (3, 5, 7, 19, 31, 223)
ROOTS = (19, 31, 223)


def divisors_from_roots():
    return sorted(
        prod(roots)
        for count in range(len(ROOTS) + 1)
        for roots in combinations(ROOTS, count)
    )


def check_composites():
    # For each D certify exclusion of b = 1 through len(row), with j=1.
    # Equalities are checked by integer division, with no primality oracle.
    witnesses = {
        1: (3, 1483, 3, 5, 3, 85121, 3, 5, 3, 7, 3, 5, 3),
        19: (3, 5, 3, 29, 3, 5, 3),
        31: (3, 23, 3, 5, 3, 258253, 3),
        223: (3, 557, 3, 13, 3, 373, 3),
        589: (3, 5, 3, 7, 3, 5, 3),
        4237: (3, 11, 3, 31, 3, 7, 3),
        6913: (3, 7, 3, 179, 3, 5954939, 3),
        131347: (3, 13, 3, 389, 3, 11, 3),
    }
    assert sorted(witnesses) == divisors_from_roots()
    for d, row in witnesses.items():
        assert len(row) == (13 if d == 1 else 7)
        for b, factor in enumerate(row, 1):
            n = 2**b * Z * d - 1
            assert 1 < factor < n and n % factor == 0, (d, b, factor)
    return sum(map(len, witnesses.values()))


def check_mass():
    # Each non-stem child r contributes at most 1.01/(z*r).
    stem_rho = prod(F(p + 1, p) for p in STEM)
    outside = 2 / stem_rho - 1
    assert stem_rho == F(262144, 131347)
    assert outside == F(275, 131072)
    # x = q+1 >= 2*z, so 2/(q-1) <= 2.01/(q+1).
    assert 2 * 2 * Z <= F(201, 100) * (2 * Z - 2)
    assert F(2 * Z * 3, 2 * Z * 3 - 2) <= F(101, 100)
    good_roots = F(101, 100) * outside
    pure = F(201, 100) * (F(1, 2**13) + F(1, Z - 1))
    stem_only = F(201, 100 * 256) * sum(
        F(1, d) for d in divisors_from_roots() if d > 1
    )
    charged = good_roots + pure + stem_only
    assert charged == F(6792803018987, 2203636989952000)
    assert charged < F(1, 300)
    # Product(1+t) <= 1/(1-sum(t)) for t>=0 and sum(t)<1.
    # The lower bound a>=64 is enough. e>=2 gives rho(K)<=1+1/z^2.
    lower_rho_t = 2 * (1 - F(1, 300 * Z)) / (
        (1 + F(1, 2**64)) * (1 + F(1, Z**2))
    )
    assert 2 - F(1, GAP_DEN) < lower_rho_t
    return charged, lower_rho_t


if __name__ == "__main__":
    n = check_composites()
    charged, lower = check_mass()
    print(f"{n} compositeness witnesses verified")
    print(f"z times the total chain cost <= {charged} < 1/300")
    print(f"2 - rho(T) <= {2-lower} < 1/{GAP_DEN}")
