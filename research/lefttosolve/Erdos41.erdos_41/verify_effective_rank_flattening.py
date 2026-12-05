#!/usr/bin/env python3
"""Finite checks for the greedy extraction and dyadic histogram inequalities."""
from fractions import Fraction
from itertools import combinations


def verify_selection(values, cap, slope):
    witnesses = {}
    for i in range(len(values) - 1):
        for m in range(1, min(cap, len(values) - 1 - i) + 1):
            if values[i + m] - values[i] > slope * m:
                witnesses[i] = m
                break
    stop = 0
    selected = []
    for i, m in witnesses.items():
        if i >= stop:
            stop = i + m
            selected.extend(values[i:stop])
    assert len(selected) >= len(witnesses)
    for lo in range(0, 11, 2):
        for hi in range(lo + 1, 13, 3):
            count = sum(lo <= value < hi for value in selected)
            assert (count - 2 * cap) * slope <= hi - lo


def verify_histogram(values):
    # Scale heights by a common denominator of all the bin widths.
    widths = (8, 4, 2, 1)
    hist = {}
    energies = {}
    for h in widths:
        bins = [0] * (16 // h)
        for v in values:
            bins[v // h] += 1
        hist[h] = [bins[t // h] * (8 // h) for t in range(16)]
        energies[h] = sum(g * g for g in hist[h])
    for coarse in widths:
        for fine in widths:
            if fine > coarse:
                continue
            left, right = hist[coarse], hist[fine]
            increment = sum((u - v) ** 2 for u, v in zip(left, right))
            assert increment == energies[fine] - energies[coarse]
            for t in range(coarse // 4 + 1):
                a = sum(left[u] * left[u + t] for u in range(16 - t))
                b = sum(right[u] * right[u + t] for u in range(16 - t))
                assert coarse * a >= (coarse - t) * energies[coarse]
                assert (a - b) ** 2 <= 4 * energies[fine] * increment
                nearby = sum(abs(x + t - y) <= 2 * fine for x in values for y in values)
                assert fine * b <= 64 * nearby


def main():
    extracts = checks = 0
    for n in (3, 4, 5, 6):
        for values in combinations(range(11), n):
            for cap in (1, 2, 3):
                for slope in (Fraction(2, 3), Fraction(5, 3), Fraction(3)):
                    verify_selection(values, cap, slope)
                    extracts += 1
    for n in (3, 5):
        for values in combinations(range(12), n):
            verify_histogram(values)
            checks += 1
    print(f"{extracts} greedy subfamily cases and {checks} complete dyadic histogram cases pass")


if __name__ == "__main__":
    main()
