"""Check the trace-free comparison rows on every subset of a 4-by-4 grid.

All squared distances and determinants are exact integers. The minimum support
size is computed over all pairs of independent rows whose first row is pinned.
"""
from collections import Counter
from itertools import combinations
import json


points = [(i//4, i%4) for i in range(16)]
edges = []
for u, v in combinations(range(16), 2):
    dx = points[u][0]-points[v][0]
    dy = points[u][1]-points[v][1]
    edges.append(((1 << u) | (1 << v), dx*dx+dy*dy, dx*dx, dx*dy))
bins = Counter()
support_sizes = Counter()
example = {}
for sites in range(1 << len(points)):
    inside = [e for e in edges if e[0] & sites == e[0]]
    n = sites.bit_count()
    multiplicities = Counter(e[1] for e in inside)
    rare = sum(k <= n for k in multiplicities.values())
    if rare >= n//2:
        continue
    bins[n, rare] += 1
    rows = []
    for a, b in combinations(inside, 2):
        if a[1] != b[1]:
            continue
        x, y = a[2]-b[2], a[3]-b[3]
        if x or y:
            rows.append((a[0] | b[0], bool(a[0] & b[0]), x, y))
    best = None
    for s in rows:
        if not s[1]:
            continue
        for t in rows:
            det = s[2]*t[3]-s[3]*t[2]
            if not det:
                continue
            support = (s[0] | t[0]).bit_count()
            if best is None or support < best[0]:
                best = (support, s, t, det)
    assert best is not None and best[0] <= 7
    support_sizes[best[0]] += 1
    if n == 16:
        example = {"sites": n, "rare_distances": rare, "support": best[0],
                   "first_row": best[1], "second_row": best[2], "determinant": best[3]}
print(json.dumps({
    "arithmetic": "exact integers",
    "configurations": 1 << len(points),
    "below_threshold": sum(bins.values()),
    "counts_by_size_and_rare_count": {f"{n},{r}": k for (n,r),k in sorted(bins.items())},
    "minimum_pinned_witness_support": dict(sorted(support_sizes.items())),
    "complete_grid_witness": example,
    "qualification": "This finite census verifies the 4-by-4 integer grid. The arbitrary-plane proof has a separate Lean checker."
}, indent=2))
