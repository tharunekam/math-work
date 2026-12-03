"""Probe an ordered-tail product-stop-loss comparison stronger than target.

This is a structural lemma test, not the main coefficient evaluator. Floating
arithmetic locates possible failures; every reported failure is recertified
using integer arithmetic with the exact common denominator.
"""

from collections import Counter
from itertools import product
from math import comb, factorial, prod
import json
import random

import numpy as np

from convexity_probe import compositions


def distributions(n):
    r = 2 * n - 2
    left = []
    for counts in compositions(r, n):
        mass = factorial(r) // prod(factorial(c) for c in counts)
        left.append((tuple(n * sum(counts[j:]) for j in range(1, n)), mass))
    right = Counter()
    for bits in product((0, 1), repeat=n):
        c = sum(bits)
        exponent = tuple(r + 2 * (c - n * b) for b in bits)
        right[tuple(sum(exponent[j:]) for j in range(1, n))] += 1
    return left, list(right.items())


def exact_gap(n, left, right, thresholds):
    def stoploss(t):
        return prod(max(x - a, 0) for x, a in zip(t, thresholds) if a is not None)

    a = sum(mass * stoploss(t) for t, mass in left)
    b = sum(mass * stoploss(t) for t, mass in right)
    da = n ** (2 * n - 2)
    db = 2**n
    return {"thresholds": thresholds, "numerator": a * db - b * da,
            "denominator": da * db, "left_numerator": a, "right_numerator": b}


def probe(n, samples=None, seed=121687):
    degree = n * (2 * n - 2)
    left, right = distributions(n)
    av = np.array([t for t, _ in left], dtype=float)
    bv = np.array([t for t, _ in right], dtype=float)
    aw = np.array([mass / n ** (2 * n - 2) for _, mass in left])
    bw = np.array([mass / 2**n for _, mass in right])
    if samples is None:
        thresholds = product((None,) + tuple(range(-1, degree + 1)), repeat=n - 1)
    else:
        rng = random.Random(seed)
        thresholds = (tuple(None if rng.randrange(5) == 0 else rng.randrange(-1, degree + 1)
                            for _ in range(n - 1))
                      for _ in range(samples))
    minimum = (float("inf"), None)
    for a in thresholds:
        active = [j for j in range(n - 1) if a[j] is not None]
        thresholds_active = [a[j] for j in active]
        lhs = aw @ np.prod(np.maximum(av[:, active] - thresholds_active, 0), axis=1)
        rhs = bw @ np.prod(np.maximum(bv[:, active] - thresholds_active, 0), axis=1)
        gap = lhs - rhs
        if gap < minimum[0]:
            minimum = (gap, a)
        if gap < -1e-8 * max(1.0, abs(lhs), abs(rhs)):
            receipt = exact_gap(n, left, right, a)
            if receipt["numerator"] < 0:
                return {"n": n, "stronger_lemma_obstruction": receipt}
    return {"n": n, "no_obstruction_found": True, "minimum_gap": minimum}


if __name__ == "__main__":
    print(json.dumps(probe(4), indent=2))
    print(json.dumps(probe(5, samples=10000), indent=2))
