#!/usr/bin/env python3
"""Exact regression checks of the periodic-refill finite countermodel.
The periodization and Thue density argument are mathematical, not tested here.
"""
from fractions import Fraction as F
from itertools import combinations
import hashlib
import json
import math
import platform
from pathlib import Path


def metric(a, b):
    x, y = a[0] - b[0], a[1] - b[1]
    return x*x + x*y + y*y


def arithmetic(L):
    assert L >= 200 and L % 8 == 0
    s2 = F(L*L+1, L*L)
    n = L*L+2
    t = (3*L//8)**2
    R = F(L, 16)
    m = L//8+2
    # Upper bound uses sqrt(3) < 7/4 and sqrt(1+u) <= 1+u/2.
    upper_D = F(7, 4)*(1+F(1, 2*L*L))*(L-1)+3
    assert L-1 >= 160 and upper_D < 2*L
    assert n >= 23801 and 14*t > n and 19*t > n
    assert 1 < s2 < (1+F(4, L))**2
    assert math.gcd(L*L+1, L*L) == 1 and s2.denominator == L*L
    assert F(L, 8) < s2.denominator
    # Lower bound on central depth using sqrt(3) > 3/2 and s>=1.
    assert R+1 < F(3*L, 32)
    assert m > 2*R+1 and m*m*(s2-1) < 1
    assert R > upper_D/32
    return {"L": L, "n": n, "t": t, "R": str(R), "m": m,
            "squared_side": str(s2), "period_excess": str(m*m*(s2-1)),
            "upper_D": str(upper_D)}


def actual_blocks(L):
    seen = set()
    count = 0
    lo, hi = L//8, 7*L//8
    for i in range(lo, hi, 2):
        for j in range(lo, hi, 2):
            tri = ((i, j), (i+1, j), (i, j+1))
            assert all(lo <= x < hi and lo <= y < hi for x, y in tri)
            assert all(p not in seen for p in tri)
            assert all(metric(a,b) == 1 for a,b in combinations(tri, 2))
            seen.update(tri)
            count += 1
    assert count == (3*L//8)**2 and len(seen) == 3*count
    return count


sizes = list(range(200, 20001, 8))
for L in sizes:
    arithmetic(L)
selected = [200, 208, 256, 512]
counts = {str(L): actual_blocks(L) for L in selected}
receipt = {
    "command": "python /mnt/data/w57-periodic-refill-check.py",
    "python": platform.python_version(),
    "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "arithmetic_cases": len(sizes),
    "sizes": [sizes[0], sizes[-1], 8],
    "explicit_index_block_counts": counts,
    "total_explicit_triangles": sum(counts.values()),
    "first_example": arithmetic(200),
    "status": "pass",
    "scope": "exact rational arithmetic and disjoint triangle indices; not a Lean proof or an optimizer search",
}
print(json.dumps(receipt, indent=2, sort_keys=True))
