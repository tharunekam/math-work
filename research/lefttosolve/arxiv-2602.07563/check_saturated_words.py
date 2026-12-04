"""Exact rational agreement of labelled words, row coefficients, and graph components."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb


def word_weight(word, w):
    endpoints, heads = set(), set()
    factor = F(1)
    for x, y in word:
        endpoints.update((x, y))
        heads.add(y)
        factor *= w / (len(endpoints) - len(heads) + len(heads) * w)
    return factor, len(heads)


def is_connected(word, labels):
    if not word:
        return False
    used = {v for e in word for v in e}
    if len(used) != labels:
        return False
    seen = {next(iter(used))}
    for _ in used:
        for x, y in word:
            if x in seen or y in seen:
                seen.update((x, y))
    return seen == used


def check(w, max_i=3, max_order=4):
    row = defaultdict(F)
    counts = defaultdict(F)
    connected = defaultdict(F)
    for i in range(max_i + 1):
        row[i, 0, 0] = F(1)
        counts[i, 0, 0] = F(1)
        edges = tuple(product(range(i), repeat=2))
        for t in range(1, max_order + 1):
            for d in range(1, min(i, t) + 1):
                row[i, t, d] = (i * row[i - 1, t, d] + w * (
                    d * i * row[i, t - 1, d] +
                    i * (i - d + 1) * row[i, t - 1, d - 1]
                )) / (i + d * (w - 1))
            for word in product(edges, repeat=t):
                weight, d = word_weight(word, w)
                counts[i, t, d] += weight
                if is_connected(word, i):
                    connected[i, t] += weight
    total = lambda i, t: sum(counts[i, t, d] for d in range(i + 1))
    comparisons = 0
    for i in range(max_i + 1):
        for t in range(max_order + 1):
            for d in range(i + 1):
                assert row[i, t, d] == counts[i, t, d]
                comparisons += 1
            if i:
                component_sum = sum(
                    comb(i - 1, s - 1) * connected[s, q] * total(i - s, t - q)
                    for s in range(1, i + 1) for q in range(1, t + 1))
                assert total(i, t) == total(i - 1, t) + component_sum
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    print(sum(check(w) for w in [F(1, 3), F(1), F(7, 2)]),
          "exact labelled-word and component-recurrence agreements")
