#!/usr/bin/env python3
"""Third inventory check: subset-sum uniqueness and exact Gram determinant."""
from itertools import combinations, product
from math import gcd
import json

R = tuple(r for r in product(range(-3, 4), repeat=3) if any(r))
patterns = []
for w in combinations(range(1, 19, 2), 3):
    if gcd(*w) != 1:
        continue
    sums = {sum(x for x, b in zip(w, bits) if b) for bits in product((0,1), repeat=3)}
    if len(sums) != 8:
        continue
    kernel = [r for r in R if sum(x*y for x,y in zip(r,w)) == 0]
    if not kernel:
        continue
    u = kernel[0]
    uu = sum(x*x for x in u)
    # Strict Cauchy-Schwarz certifies independence of two integer vectors.
    if any(uu*sum(x*x for x in v) > sum(x*y for x,y in zip(u,v))**2 for v in kernel):
        patterns.append(w)
print(json.dumps(patterns, separators=(',',':')))
assert len(patterns) == 20
