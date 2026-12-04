"""Check the saved blocker by a second method, sweeping exact interval endpoints."""
from fractions import Fraction as F
import json
from itertools import groupby, combinations
from math import ceil, floor
from pathlib import Path

data = json.loads(Path(__file__).with_name("grid-certificate.json").read_text())
q = data["cells"]
left, right = map(F, data["certified_slope_interval"])
points = [F(1, 2 ** (2 ** n)) for n in range(4)]
cells = sorted(data["hole_cells"])
assert len(cells) == len(set(cells)) and all(0 <= j < q for j in cells)
assert F(len(cells), q) == F(data["hole_length"])
arcs = []
for _, block in groupby(enumerate(cells), key=lambda pair: pair[1] - pair[0]):
    run = [j for _, j in block]
    arcs.append((F(run[0], q), F(run[-1] + 1, q)))

# For a slope s the covered translation intervals are [l+t-s*x,r+t-s*x].
# Retain every integral translate t that can meet [0,1] for any s in the window.
strips = []
for x in points:
    for l, r in arcs:
        first = ceil(min(left*x, right*x) - r)
        last = floor(1 + max(left*x, right*x) - l)
        for t in range(first, last + 1):
            strips.append((l+t, r+t, x))
endpoints = {(F(0), F(0)), (F(1), F(0))}
for l, r, x in strips:
    endpoints.update(((l, x), (r, x)))
breaks = {left, right}
for (a,x), (b,y) in combinations(endpoints, 2):
    if x != y:
        s = (a-b)/(x-y)
        if left < s < right:
            breaks.add(s)
breaks = sorted(breaks)
test_slopes = breaks + [(a+b)/2 for a,b in zip(breaks,breaks[1:])]
for s in test_slopes:
    edge = F(0)
    intervals = sorted((l-s*x,r-s*x) for l,r,x in strips)
    for l,r in intervals:
        if r < 0:
            continue
        if l > edge:
            break
        edge = max(edge,r)
        if edge >= 1:
            break
    if edge < 1:
        raise AssertionError(f"Gap at slope {s} beyond {edge}")
print(json.dumps({"verified": True, "method": "exact affine endpoint arrangement",
                  "linear_arcs_per_period": len(arcs), "strips": len(strips),
                  "critical_slopes_including_endpoints": len(breaks),
                  "critical_slopes_and_open_cells_tested": len(test_slopes),
                  "covered_translations": "all real, by periodicity",
                  "normalized_hole_length": str(F(len(cells),q))}, indent=2))
