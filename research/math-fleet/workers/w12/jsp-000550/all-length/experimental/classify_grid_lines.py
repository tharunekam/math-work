#!/usr/bin/env python3
"""Classify all rational lines supported on the 25 roots of the length-five curve."""
import hashlib
import json
import math
from fractions import Fraction
from itertools import combinations
from pathlib import Path


GRID = [(x, y) for x in range(-2, 3) for y in range(-2, 3)]
DERIV = [24, -6, 4, -6, 24]
RATIOS = [(1, 2), (1, 3), (1, 4), (1, 6), (1, 12), (2, 3), (3, 4)]


def pullback(a, b, t, d):
    coefficients = [Fraction(0)] * 6
    for n, f in [(1, 4), (3, -5), (5, 1)]:
        for j in range(n + 1):
            coefficients[j] += a * f * math.comb(n, j) * t**j * d**(n-j)
        coefficients[n] -= b * f
    assert coefficients[-1]
    return coefficients


def remove_root(poly, x):
    quotient = [poly[-1]]
    for coefficient in reversed(poly[1:-1]):
        quotient.append(coefficient + x * quotient[-1])
    remainder = poly[0] + x * quotient[-1]
    return None if remainder else list(reversed(quotient))


def solve(a, b):
    candidates = set()
    for (x, y), (z, w) in combinations(GRID, 2):
        if z == x:
            continue
        t = Fraction(w-y, z-x)
        candidates.add((t, y-t*x))
    for x, y in GRID:
        t = Fraction(b * DERIV[x+2], a * DERIV[y+2])
        candidates.add((t, y-t*x))
    lines = []
    for t, d in sorted(candidates):
        poly = pullback(a, b, t, d)
        nodes = []
        for x, y in GRID:
            if t*x+d != y:
                continue
            e = 0
            while len(poly) > 1 and (new_poly := remove_root(poly, x)) is not None:
                poly = new_poly
                e += 1
            nodes.append((x, y, e))
        if len(poly) == 1:
            assert sum(e for _,_,e in nodes) == 5
            lines.append(dict(slope=str(t), intercept=str(d), coefficient=str(poly[0]), nodes=nodes))
    return dict(nonvertical_candidates=len(candidates), complete_nonvertical_lines=lines)


if __name__ == '__main__':
    p=Path(__file__)
    print(json.dumps(dict(source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                          vertical_lines=list(range(-2,3)),
                          cases={f'{b}/{a}':solve(a,b) for a,b in RATIOS}), indent=2))
