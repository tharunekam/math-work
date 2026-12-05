"""Exact finite checks for the physical-window / rank transport identities."""

from fractions import Fraction
from itertools import combinations
from math import comb
import json


def check_transport(marks, lags, q):
    k = len(marks)
    n = marks[-1] - marks[0]
    differences = {x for lag in lags for x in lag}
    losses = []
    missing = []
    costs = []
    for r, lag in enumerate(lags, start=1):
        t = q * r
        s = sum(map(len, lags[:r]))
        b = comb(t, 2) - t * s + n * r * (r + 1) // 2
        loss = sum(t - v for v in range(1, t) if v not in differences)
        edge = n * r * (r + 1) // 2 - sum(map(sum, lags[:r]))
        cost = sum(max(v - t, 0) if d <= r else max(t - v, 0)
                   for d, seq in enumerate(lags, start=1) for v in seq)
        assert cost == b - edge - loss >= 0
        windows = [sum(x < point <= x + t for point in marks)
                   for x in range(marks[0] - t, marks[-1])]
        assert sum(comb(c, 2) for c in windows) == comb(t, 2) - loss
        for d, seq in enumerate(lags, start=1):
            assert sum(max(c - d, 0) for c in windows) == sum(max(t - v, 0) for v in seq)
        losses.append(edge)
        missing.append(loss)
        costs.append(cost)
        gaps = [b - a for a, b in zip(marks, marks[1:])]
        assert edge == sum(comb(r - j + 1, 2) * (gaps[j - 1] + gaps[k - j - 1])
                           for j in range(1, r))
        h = r
        moment = Fraction(h * (h * h - 1), 12)
        mid = Fraction(h + 1, 2)
        covariance_loss = n * moment - sum((d - mid) * sum(seq)
                                           for d, seq in enumerate(lags[:h], start=1))
        assert covariance_loss >= 0
        assert sum(losses) + covariance_loss == mid * edge
        assert sum(missing) <= mid * loss
        ceiling = q * (h + 1)
        squared = bias_squared = 0
        for d, seq in enumerate(lags[:h], start=1):
            for value in seq:
                clipped = min(ceiling, value)
                z = clipped - q * d
                overshoot = value - clipped
                remainder = z % q
                wrong = sum(max(value - q * j, 0) if d <= j else max(q * j - value, 0)
                            for j in range(1, h + 1))
                assert 2 * q * q * wrong == (
                    q * (z * z + q * z + 2 * q * (h - d + 1) * overshoot)
                    + q * remainder * (q - remainder))
                squared += (2 * z + q) ** 2
                bias_squared += (2 * clipped - q * h) ** 2
        assert squared <= 8 * q * sum(costs) + s * q * q
        bound = ((2 * q * n - q * q * (k - (3 * h + 1) / Fraction(2))) * moment
                 + 2 * q * sum(costs) - 2 * q * covariance_loss + Fraction(s * q * q, 4))
        assert bias_squared <= 4 * bound
        if 2 * ceiling - q * h >= s:
            assert 3 * bias_squared >= s * (s * s - 1)
    return k - 1


def main():
    families = 0
    pairs = 0
    for k in range(2, 15):
        for marks in combinations(range(14), k):
            lags = [[marks[i + d] - marks[i] for i in range(k - d)] for d in range(1, k)]
            if len({x for seq in lags for x in seq}) != k * (k - 1) // 2:
                continue
            families += 1
            for q in sorted({1, k, 2 * k}):
                pairs += check_transport(marks, lags, q)
    print(json.dumps(dict(interval=[0, 13], sidon_sets=families, q_values=["1", "K", "2K"],
                          ruler_scale_step_triples=pairs), indent=2))


if __name__ == "__main__":
    main()
