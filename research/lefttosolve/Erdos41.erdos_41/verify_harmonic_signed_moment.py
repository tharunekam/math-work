#!/usr/bin/env python3
"""Check capped positive signed triple bounds and interval hinges exactly."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement


def weight(s, u):
    return 1 / max(Fraction(s), Fraction(u, 2))


def main():
    triple_tests = grids = 0
    for a, b, c in combinations(range(1, 41), 3):
        for u in {1, max(1, c // 2 - 1), c // 2}:
            if 2 * u > c:
                continue
            signed = [c - (b - a), c + (b - a)]
            if a + b > c:
                signed.append(a + b - c)
            paid = sum(weight(s, u) for s in signed)
            hinge = max(Fraction(), 1 - Fraction(3 * c, 5 * b))
            assert paid >= Fraction(2, c) + Fraction(5, 2 * c) * hinge
            for t in (Fraction(3, 5), Fraction(2, 3)):
                span = max(Fraction(), Fraction(1, c) - t / b)
                assert span == max(Fraction(), 1 - t * c / b) / c
            triple_tests += 1
    for n in (3, 4, 5):
        for values in combinations(range(1, 19), n):
            sums = [sum(parts) for parts in combinations_with_replacement(values, 3)]
            if len(set(sums)) != len(sums):
                continue
            signed = []
            for a, b, c in combinations(values, 3):
                signed.extend((c + a - b, c + b - a))
                if a + b > c:
                    signed.append(a + b - c)
            assert len(signed) == len(set(signed))
            grids += 1
    print(f"{triple_tests} capped hinge triples and {grids} exact B3 signed budgets pass")


if __name__ == "__main__":
    main()
