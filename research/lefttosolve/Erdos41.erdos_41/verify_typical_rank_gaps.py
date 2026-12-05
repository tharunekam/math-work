#!/usr/bin/env python3
"""Check the finite interval-cover maximal bound and central gap multiplicities."""
from fractions import Fraction
from itertools import combinations


def validate(values, intervals, cap, slope):
    last = len(values) - 1
    component = [next((i for i, (left, right) in enumerate(intervals)
                       if left <= value <= right), None) for value in values]
    outside = sum(item is None for item in component[:-1])
    width = sum(right - left for left, right in intervals)
    witness = {}
    internal = {}
    for i in range(last):
        for m in range(1, min(cap, last - i) + 1):
            if values[i + m] - values[i] > slope * m:
                witness.setdefault(i, m)
                if component[i] is not None and component[i] == component[i + m]:
                    internal.setdefault(i, m)
    assert len(witness) <= outside + len(intervals) * cap + width / slope
    # Every internal starting rank has a disjoint witness cover of total
    # rank-length at most the sum of value-interval widths divided by slope.
    stop = 0
    rank_length = 0
    covered = set()
    for i, m in internal.items():
        if i < stop:
            continue
        stop = i + m
        rank_length += m
        covered.update(range(i, stop))
    assert set(internal) <= covered
    assert rank_length <= width / slope


def main():
    count = 0
    covers = [[], [(1, 5)], [(0, 2), (4, 7)], [(1, 3), (6, 6), (8, 9)]]
    for length in range(3, 7):
        for values in combinations(range(10), length):
            for intervals in covers:
                for cap in (1, 2, length - 1):
                    for slope in (Fraction(1, 2), Fraction(1), Fraction(5, 2)):
                        validate(values, intervals, cap, slope)
                        count += 1
    for n in range(16, 129, 2):
        for m in range(1, n // 8 + 1):
            mult = [sum(i <= j < i + m for i in range(n // 2, n - m + 1))
                    for j in range(n)]
            assert all(number <= m for number in mult)
            assert all(mult[j] == m for j in range((5 * n + 7) // 8, 7 * n // 8))
    print(f"{count} finite interval-cover tests; all central multiplicities pass")


if __name__ == "__main__":
    main()
