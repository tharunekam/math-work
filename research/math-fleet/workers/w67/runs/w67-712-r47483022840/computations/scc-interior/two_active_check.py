"""Finite exact checks of the general two-active scalar identities."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json

cases = 0
strict_cases = 0
digest = sha256()
for integers in product(range(1, 5), repeat=8):
    A, B, C, D, alpha, beta, gamma, delta = [F(x, 5) for x in integers]
    edges = [1 - delta - A, 1 - alpha - B, 1 - beta - C, 1 - gamma - D]
    if min(edges) < 0:
        continue
    R, S = alpha + gamma, beta + delta
    Z = A * alpha + B * beta + C * gamma + D * delta
    gap = sum(x * y for x, y in zip(edges, [alpha, beta, gamma, delta], strict=True))
    assert R + S - R * S - Z == gap
    assert Z <= R + S - R * S
    if any(edges):
        assert Z < R + S - R * S
        strict_cases += 1
    cases += 1
    digest.update(json.dumps(integers, separators=(',', ':')).encode())

rectangle_cases = 0
for integers in product(range(1, 8), repeat=4):
    r, s, u, v = [F(x, 8) for x in integers]
    x, y = 2 - s - u, 2 - r - v
    if min(x, y) <= 1:
        continue
    lower = x + y - x * y
    expected = r + s - r * s
    assert lower - expected == u * (y - 1) + v * (x - 1) + u * v
    assert expected <= lower
    rectangle_cases += 1
print(json.dumps(dict(cycle_gap_cases=cases, strict_cycle_gap_cases=strict_cases,
                      rectangle_cases=rectangle_cases, instances_sha256=digest.hexdigest()), sort_keys=True))
