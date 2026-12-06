"""Exact finite replay for the generic area-preserving shear result.

All values are Python integers. The universal theorem has its own Lean gate.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json


def displacement(edge):
    (x, y), (u, v) = edge
    dx, dy = x - u, y - v
    return (dx, dy) if (dx, dy) > (0, 0) else (-dx, -dy)


def polynomial(vector):
    x, y = vector
    return (x*x + y*y, 2*x*y, y*y)


def audit(points, parameters):
    edges = list(combinations(points, 2))
    vectors = Counter(map(displacement, edges))
    laws = {polynomial(v): v for v in vectors}
    assert len(laws) == len(vectors)
    size = len(points)
    observed = []
    for t in parameters:
        fibers = defaultdict(set)
        counts = Counter()
        for (x, y), multiplicity in vectors.items():
            coeff = polynomial((x, y))
            squared = (x + t*y)**2 + y*y
            assert squared == coeff[0] + t*coeff[1] + t*t*coeff[2]
            fibers[squared].add(coeff)
            counts[squared] += multiplicity
        actual = Counter((x + t*y - (u+t*v))**2 + (y-v)**2 for (x,y),(u,v) in edges)
        assert counts == actual
        generic = all(len(fiber) == 1 for fiber in fibers.values())
        rare = sum(1 for m in actual.values() if 1 <= m <= size)
        if generic:
            assert max(actual.values(), default=0) <= max(0, size-1)
            assert rare == len(vectors) == len(actual)
            assert rare >= max(0, size-1)
        observed.append((t, generic, len(actual), rare))
    return observed


grid = [(x, y) for x in range(4) for y in range(3)]
params = [-7, -2, -1, 0, 1, 2, 7, 32]
total = typical = 0
for mask in range(1 << len(grid)):
    pts = [p for i, p in enumerate(grid) if mask & (1 << i)]
    for _, generic, _, _ in audit(pts, params):
        total += 1
        typical += generic

line = audit([(j, 3*j) for j in range(15)], params)
assert all(row[1:] == (True, 14, 14) for row in line)
print(json.dumps({
    "arithmetic": "exact integers",
    "configurations": 1 << len(grid),
    "sampled_parameters": params,
    "configuration_parameter_pairs": total,
    "generic_pairs": typical,
    "nongeneric_pairs": total - typical,
    "four_by_three_grid": audit(grid, params),
    "fifteen_collinear_sites": line,
    "qualification": "Finite regression checks cover all subsets of the 4-by-3 grid. The universal claims use the separate Lean theorem."
}, indent=2))
