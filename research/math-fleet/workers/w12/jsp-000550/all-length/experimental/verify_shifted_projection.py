#!/usr/bin/env python3
"""Exact numerical and arithmetic-progression controls for the separation bounds."""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path


def primes_dividing(u):
    return [p for p in range(2, u + 1)
            if u % p == 0 and all(p % j for j in range(2, math.isqrt(p) + 1))]


def main():
    c = Fraction(103883, 100000)
    z = 1 + 2 * c
    upper = sum(z**j / math.factorial(j) for j in range(25)) + (
        z**25 / math.factorial(25) / (1 - z / 26))
    assert upper < 22 and 4 * 24000 > 66**2 * 22
    progressions = covers = 0
    for k in range(2, 13):
        factorial = math.factorial(k)
        for u in range(2, 10):
            primes = primes_dividing(u)
            for v in range(1, 12):
                if math.gcd(u, v) != 1:
                    continue
                for n, m in [(2, 2 + k), (13, 44), (2, 85), (50, 65)]:
                    diffs = {v * b - u * a for b in range(m + 1, m + k + 1) if b % u
                             for a in range(n + 1, n + k + 1)}
                    t = sum(b % u != 0 for b in range(m + 1, m + k + 1))
                    met = set()
                    S = 0
                    for r in range(1, u):
                        bs = [b for b in range(m + 1, m + k + 1) if b % u == r]
                        if not bs:
                            continue
                        first = v * bs[0] - u * (n + k)
                        ell = k + v * (len(bs) - 1)
                        terms = [first + u * j for j in range(ell)]
                        S += ell
                        assert all(terms)
                        met.update(terms)
                        minimum = math.factorial(ell) // math.lcm(*range(1, ell + 1))
                        for p in primes:
                            while minimum % p == 0:
                                minimum //= p
                        defect = abs(math.prod(terms)) // math.lcm(*(abs(a) for a in terms))
                        assert defect % minimum == 0
                        progressions += 1
                    assert diffs <= met and S <= (u + v) * t
                    covers += 1
    source = Path(__file__)
    print(json.dumps(dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                          exp_1_plus_2c_upper=str(upper),
                          checks_of_progression_defect=progressions,
                          checks_of_support_cover_and_exponent=covers), indent=2))


if __name__ == '__main__':
    main()
