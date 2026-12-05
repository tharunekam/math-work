"""Exact finite checks of the conditioning and square construction for ordered weight profiles."""
from fractions import Fraction
from itertools import combinations
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def block_conditioning():
    """Total variation is the maximum over all indicators of changes in a conditional mean."""
    tests = 0
    for sites in range(2, 39):
        for r in range(1, sites + 1):
            for weight in range(1, sites):
                u = Fraction(weight, sites)
                if not Fraction(1, 4) <= u <= Fraction(3, 4):
                    continue
                mass = [Fraction(choose(r, x)*choose(sites-r, weight-x), comb(sites, weight))
                        for x in range(r+1)]
                for bit, prob in ((0, 1-u), (1, u)):
                    conditioned = [Fraction(choose(r-1, x-bit)*choose(sites-r, weight-x),
                                            choose(sites-1, weight-bit)) for x in range(r+1)]
                    assert sum(conditioned) == sum(mass) == 1
                    tv = sum(abs(a-b) for a, b in zip(conditioned, mass))/2
                    assert 16 * r * prob**2 * tv**2 <= 1
                    tests += 1
    return tests


def block_realization():
    """Compare literal vertex counts with every allowed triple of disjoint segment counts."""
    tests = 0
    for n in range(2, 11):
        for i, j in combinations(range(n), 2):
            prefix, middle, suffix = i, j-i-1, n-j-1
            fixed = (1 << i) | (1 << j)
            seen = {}
            for x in range(1 << n):
                if x & fixed:
                    continue
                a = (x & ((1 << i) - 1)).bit_count()
                c = (x >> (j+1)).bit_count()
                key = a, c, x.bit_count()
                seen[key] = seen.get(key, 0) + 1
            for a in range(prefix+1):
                for c in range(suffix+1):
                    for h in range(n-1):
                        count = choose(prefix, a)*choose(middle, h-a-c)*choose(suffix, c)
                        assert count == seen.get((a, c, h), 0)
                        tests += 1
    return tests


if __name__ == "__main__":
    print("conditional total-variation bounds", block_conditioning())
    print("three-segment square realization counts", block_realization())
