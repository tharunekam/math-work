"""Exact arithmetic verifier for the signed ordered-difference model."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import json


def parameters(k):
    amplitude = 1 + isqrt((k * k - 1) // 24)
    best_num, best_den, best_h = 0, 1, 0
    for h in range(1, k):
        size = h * (2 * k - h - 1) // 2
        weight = h * (h + 1) * (3 * k - 2 * h - 1) // 6
        num, den = size * (size + 1 + 4 * amplitude), 2 * weight
        if num * best_den > best_num * den:
            best_num, best_den, best_h = num, den, h
    threshold = Fraction(best_num, best_den)
    return amplitude, -(-best_num // best_den), best_h, threshold


def check_corners(k):
    amplitude, step, _, _ = parameters(k)
    diameter = step * (k - 1) + 2 * amplitude
    groups = [(d, indices) for d in range(1, k)
              for r in range(1, k - d + 1)
              for indices in combinations(range(k - d), r)]
    totals = [0] * len(groups)
    for signs in product((-amplitude, amplitude), repeat=k):
        marks = [step * i + amplitude + x for i, x in enumerate(signs)]
        assert 0 <= marks[0] < marks[-1] <= diameter
        lags = [[marks[i + d] - marks[i] for i in range(k - d)]
                for d in range(1, k)]
        ascending = sorted(value for lag in lags for value in lag)
        for word in (ascending, [diameter + 1 - x for x in reversed(ascending)]):
            total = 0
            for rank, value in enumerate(word, start=1):
                total += value
                assert 2 * total >= rank * (rank + 1)
        for j, (d, indices) in enumerate(groups):
            vals = [lags[d - 1][i] for i in indices]
            totals[j] += len(vals) * sum(x * x for x in vals) - sum(vals) ** 2
    for (d, indices), total in zip(groups, totals):
        r = len(indices)
        adjacent = sum(i + d in indices for i in indices)
        # Multiply the expected centered sum by r to keep all arithmetic integral.
        exact = 2 * amplitude ** 2 * (r * (r - 1) + adjacent)
        assert total == 2 ** k * exact
        assert 12 * exact >= r * r * (r * r - 1)
    return len(groups)


def main():
    checked = {k: check_corners(k) for k in range(3, 10)}
    samples = []
    for k in (64, 256, 1024, 4096, 16384, 65536, 262144):
        amplitude, step, h, threshold = parameters(k)
        samples.append(dict(k=k, amplitude=amplitude, integer_step=step,
                            optimizing_lag=h, threshold=str(threshold)))
    print(json.dumps(dict(corner_max_k=9, lag_subsets_at_each_k=checked,
                          samples=samples), indent=2))


if __name__ == "__main__":
    main()
