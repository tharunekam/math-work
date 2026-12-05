"""Exact finite checks for the two ordered-difference bounds."""

import json
from fractions import Fraction
from itertools import combinations


def threshold(k):
    best_num, best_den, best_h = 0, 1, 0
    for h in range(1, k):
        count = h * (2 * k - h - 1) // 2
        weight = h * (h + 1) * (3 * k - 2 * h - 1) // 6
        num, den = count * (count + 1), 2 * weight
        if num * best_den > best_num * den:
            best_num, best_den, best_h = num, den, h
    return Fraction(best_num, best_den), best_h


def check_relaxation(k):
    best, h = threshold(k)
    step = -(-best.numerator // best.denominator)
    diameter = step * (k - 1)
    labels = [step * d for d in range(1, k) for _ in range(k - d)]
    for word in (labels, [diameter + 1 - x for x in reversed(labels)]):
        total = 0
        for rank, value in enumerate(word, start=1):
            total += value
            assert 2 * total >= rank * (rank + 1)
    return h


def check_sidon(marks):
    k = len(marks)
    lags = [[marks[i + d] - marks[i] for i in range(k - d)]
            for d in range(1, k)]
    if len(set(x for lag in lags for x in lag)) != k * (k - 1) // 2:
        return False
    sums = [sum(lag) for lag in lags]
    within_lag = sum(sum(x * x for x in lag) - Fraction(s * s, len(lag))
                     for lag, s in zip(lags, sums))
    lower = Fraction(k * (k - 1) * (k - 2) * (k + 1), 48)
    assert within_lag >= lower
    # Select the least-squares affine fit, where the claimed bound is hardest.
    slopes = range(k)
    slope = Fraction(k * sum(i * x for i, x in zip(slopes, marks))
                     - sum(slopes) * sum(marks),
                     k * sum(i * i for i in slopes) - sum(slopes) ** 2)
    residuals = [x - slope * i for i, x in enumerate(marks)]
    scatter = k * sum(x * x for x in residuals) - sum(residuals) ** 2
    lag_bias = sum(Fraction((s - len(lag) * d * slope) ** 2, len(lag))
                   for d, (s, lag) in enumerate(zip(sums, lags), start=1))
    assert scatter == within_lag + lag_bias
    assert scatter >= lower
    return True


def main():
    for k in range(2, 91):
        check_relaxation(k)
    sidon_sets = 0
    for k in range(2, 16):
        sidon_sets += sum(check_sidon(marks)
                          for marks in combinations(range(15), k))
    samples = []
    for k in (16, 64, 256, 1024, 4096, 16384, 65536, 262144):
        best, h = threshold(k)
        samples.append(dict(k=k, optimizing_lag=h, threshold=str(best),
                            integer_step=-(-best.numerator // best.denominator)))
    print(json.dumps(dict(all_subset_hull_checked_k_max=90, interval=[0, 14],
                          actual_sidon_subsets_checked=sidon_sets, samples=samples),
                     indent=2))


if __name__ == "__main__":
    main()
