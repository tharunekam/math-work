"""Exact finite certificates for fixed-width prefix estimates."""
from collections import Counter
from itertools import product


def next_state(mask, difference):
    digits = {j for j in range(10) if mask >> min(j, 9 - j) & 1}
    outputs = {min(j, 9 - j) for j in range(10)
               if any(abs(j - old) == difference for old in digits)}
    return sum(1 << item for item in outputs)


rows = [[next_state(state, digit) for digit in range(10)] for state in range(32)]


def advance(vector):
    return [sum(vector[state] for state in row) for row in rows]


weights = [0] + [1] * 31
for _ in range(43):
    weights = advance(weights)
assert all(1000000 * nxt <= 8952455 * prev
           for nxt, prev in zip(advance(weights), weights))
print("All 31 positive-mask inequalities hold with lambda = 8952455/1000000.")


def valuation(n, p):
    assert n
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


u, v = 1, 0
for i in range(1, 1025):
    u, v = 19 * u + 60 * v, 6 * u + 19 * v
    assert u * u - 10 * v * v == 1
    assert valuation(v, 2) == 1 + valuation(i, 2)
    assert valuation(v, 5) == valuation(i, 5)
print("First 1024 Pell powers match both valuation identities.")


def difference(a, b, c, d):
    return abs(a - b) + 10 * abs(b - c) + 100 * abs(c - d)


maxima = []
for a in range(10):
    fibers = Counter(((b + 10 * c + 100 * d) % 125,
                      difference(a, b, c, d) % 125)
                     for b, c, d in product(range(10), repeat=3))
    maxima.append(max(fibers.values()))
assert maxima == [5, 4, 4, 4, 4, 4, 4, 4, 4, 5]
print("Three-digit joint fiber maxima by preceding digit:", maxima)
