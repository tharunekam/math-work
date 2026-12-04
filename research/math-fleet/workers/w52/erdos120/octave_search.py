"""Generate and validate a blocker for every real slope in a full octave."""
import json
from fractions import Fraction as F
from math import floor
from grid_blockers import cover_translates, robust_cells, verify_interval

q = 257
points = [F(1,2**(2**n)) for n in range(4)]
left, right = F(1), F(2)
breaks = {left,right}
for x in points:
    for i in range(floor(left*q*x),floor(right*q*x)+1):
        b = F(i,q*x)
        if left < b < right:
            breaks.add(b)
ordered = sorted(breaks)
probes = ordered + [(a+b)/2 for a,b in zip(ordered,ordered[1:])]
# The floor offsets are right-continuous for positive coordinates.
seeds = cover_translates(points, ordered, q)
cells = robust_cells(seeds, q, 0)
# Drop redundant cells while retaining a certificate on every open slope cell
# and every endpoint. Maintain counts of still-active witnesses per requirement.
requirements = list({tuple(sorted({(b+floor(q*s*x)) % q for x in points}))
                     for s in probes for b in range(q)})
remaining = [sum(c in cells and (c+1)%q in cells for c in req) for req in requirements]
assert min(remaining) >= 1
dependents = [[] for _ in range(q)]
for idx,req in enumerate(requirements):
    for c in req:
        if c in cells and (c+1)%q in cells:
            dependents[c].append((idx,(c+1)%q))
            dependents[(c+1)%q].append((idx,c))
for cell in sorted(cells):
    losses = {}
    for idx,partner in dependents[cell]:
        if partner in cells:
            losses[idx] = losses.get(idx,0)+1
    if all(remaining[idx]>loss for idx,loss in losses.items()):
        cells.remove(cell)
        for idx,loss in losses.items():
            remaining[idx]-=loss
ok, info = verify_interval(points,cells,q,left,right)
assert ok,info
print(json.dumps({"sequence":"2^(-2^n), 0 <= n < 4","cells":q,
                  "certified_slope_interval":list(map(str,[left,right])),
                  "hole_cells":sorted(cells),"hole_length":str(F(len(cells),q)),
                  "verified":ok,**info},indent=2))
