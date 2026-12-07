"""Exact conditional harmonic increments for a prime block after a finite head."""
from fractions import Fraction
from itertools import combinations
from math import prod


def reciprocal_sum(primes):
    return sum((Fraction(1, p) for p in primes), Fraction())


def survivor(primes):
    return prod((1 - Fraction(1, p) for p in primes), start=Fraction(1))


def cert(old, new, cutoff):
    beta = survivor(old)
    harmonic = sum((Fraction(1, n) for n in range(1, cutoff + 1)), Fraction())
    head_survivors = [n for n in range(1, cutoff + 1) if all(n % p for p in old)]
    assert [n for n in head_survivors if any(n % p == 0 for p in new)] == list(new)
    thresholds = {}
    excesses = {}
    for length in range(1, len(new) + 1):
        for selected in combinations(new, length):
            mass = reciprocal_sum(selected)
            delta = 1 - survivor(selected)
            thresholds[selected] = mass / delta
            excesses[selected] = mass - harmonic * beta * delta
    proper = [group for group in thresholds if group != new]
    largest_proper = max(thresholds[group] for group in proper)
    assert largest_proper < beta * harmonic < thresholds[new]
    assert all(excesses[group] < 0 for group in proper)
    assert excesses[new] > 0
    return len(proper), (largest_proper, beta * harmonic, thresholds[new]), excesses[new]


if __name__ == "__main__":
    old = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    new = (41, 43, 47, 53, 59, 61, 67, 71, 73)
    n, values, excess = cert(old, new, 752)
    floors = [value.numerator * 10**6 // value.denominator for value in values]
    assert n == 510 and floors == [1067202, 1070883, 1074654]
    assert Fraction(575008, 10**9) < excess < Fraction(575009, 10**9)
    print(f"Checked {n} nonempty proper subblocks exactly. Each satisfies the finite inequality.")
    print("Whole block violates it. Thresholds times 10^6, rounded down:", *floors)
    print("Exact excess is in (0.000575008, 0.000575009).")
