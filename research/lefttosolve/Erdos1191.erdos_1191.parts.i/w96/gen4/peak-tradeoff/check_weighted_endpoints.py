"""Exhaustive finite checks for the natural weighted lower-endpoint identity."""

from bisect import bisect_right
from itertools import combinations
from math import isqrt


def gap_labels(marks):
    labels = {}
    for lower, upper in combinations(marks, 2):
        gap = upper - lower
        if gap in labels:
            return None
        labels[gap] = lower
    return labels


def main():
    rulers = horizons = comparisons = 0
    for size in range(14):
        for marks in combinations(range(13), size):
            labels = gap_labels(marks)
            if labels is None:
                continue
            rulers += 1
            previous = 0
            for horizon in range(25):
                horizons += 1
                count = bisect_right(marks, horizon)
                weights = {x: isqrt(horizon // (x + 1)) for x in marks[:count]}
                direct = sum(isqrt(horizon // (x + 1)) for d, x in labels.items() if d <= horizon)
                reconstructed = sum(w * (bisect_right(marks, horizon + x) - bisect_right(marks, x))
                                    for x, w in weights.items())
                assert direct == reconstructed and previous <= direct
                previous = direct
                outer = bisect_right(marks, 2 * horizon)
                assert direct <= outer * sum(weights.values())
                for cutoff in range(horizon + 1):
                    comparisons += 1
                    inner = bisect_right(marks, cutoff)
                    assert (count - inner) * sum(weights[x] for x in marks[:inner]) <= direct
                difference = direct - count * sum(weights.values())
                assert difference * difference <= 4 * horizon * count * count
    assert (rulers, horizons, comparisons) == (668, 16700, 217100)
    print(f"{rulers} Sidon sets, {horizons} weighted identities and squared errors, "
          f"{comparisons} finite sandwich comparisons")


if __name__ == "__main__":
    main()
