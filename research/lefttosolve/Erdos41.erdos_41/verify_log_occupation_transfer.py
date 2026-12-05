#!/usr/bin/env python3
"""Exact rational cubic-power transfer over every interval of small sequences."""
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations


def main():
    cases = 0
    for size in range(1, 12):
        for seq in combinations(range(1, 12), size):
            counts = [bisect_right(seq, x) for x in range(13)]
            integrals = [Fraction()] * 13
            jump_sums = [Fraction()] * 13
            for x in range(1, 12):
                integrals[x + 1] = integrals[x] + counts[x] ** 3 * (
                    Fraction(1, x) - Fraction(1, x + 1)
                )
                jump_sums[x + 1] = jump_sums[x] + Fraction(
                    counts[x + 1] ** 3 - counts[x] ** 3, x + 1
                )
            for u in range(1, 12):
                for v in range(u + 1, 13):
                    left = integrals[v] - integrals[u]
                    right = jump_sums[v] - jump_sums[u]
                    right += Fraction(counts[u] ** 3, u) - Fraction(counts[v] ** 3, v)
                    assert left == right
                    cases += 1
    print(f"{cases} exact rational log-occupation transfer identities pass")


if __name__ == "__main__":
    main()
