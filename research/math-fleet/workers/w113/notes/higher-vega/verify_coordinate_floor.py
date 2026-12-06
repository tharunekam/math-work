"""Replay the weighted corner selectors for a closed coordinate-floor simplex."""
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

here = Path(__file__).resolve().parent
packet = json.loads((here / "coordinate-floor-priorities.json").read_text())
raw_graph = (here / "six-cuts-and-folds.json").read_bytes()
assert hashlib.sha256(raw_graph).hexdigest() == packet["graph_sha256"]
graph = json.loads(raw_graph)
adj = graph["rows"]
vertices = list(range(16))
edges = {(i, j) for i in vertices for j in range(i) if adj[i] & (1 << j)}
assert len(edges) == 41
assert all(bool(adj[i] >> j & 1) == bool(adj[j] >> i & 1) for i in vertices for j in vertices)
assert all(not (adj[i] >> i & 1) for i in vertices)
orders, group, weights = (packet[k] for k in ("orders", "group", "weights"))
assert len(group) == 4 and len(orders) == len(weights) == 6
assert all(sorted(p) == vertices for p in orders + group)
assert all(type(z) is int and z > 0 for z in weights)
for p in group:
    assert {(max(p[i], p[j]), min(p[i], p[j])) for i, j in edges} == edges

def corner_half(heavy, order, base, D):
    capacity = [2 * (D - 15 * base if i == heavy else base) for i in vertices]
    assert sum(capacity) == 2 * D
    left, half = D, [0] * 16
    for i in order:
        half[i] = min(left, capacity[i])
        left -= half[i]
    assert sum(half) == D and all(0 <= s <= w for s, w in zip(half, capacity))
    return half

def replay(claim):
    base, D = (claim[k] for k in ("base", "D"))
    assert 0 < 16 * base < D
    corners = list(itertools.combinations_with_replacement(vertices, 2))
    totals = dict.fromkeys(corners, 0)
    for order, weight in zip(orders, weights):
        for perm in group:
            halves = [corner_half(j, [perm[i] for i in order], base, D) for j in vertices]
            for a, b in corners:
                x, y = halves[a], halves[b]
                totals[a,b] += weight * sum(x[i]*y[j] + x[j]*y[i] for i,j in edges)
    scale = 8 * D * D * len(group) * sum(weights)
    control = Fraction(max(totals.values()), scale)
    assert control == Fraction(*claim["upper"]) < Fraction(1, 50)
    return {"floor": str(Fraction(base,D)), "upper": str(control),
            "gap_below_one_fiftieth": str(Fraction(1,50) - control),
            "physical_corner_halves": 16 * len(group) * len(orders),
            "unordered_mixed_checks": len(totals) * len(group) * len(orders),
            "worst_controls": [list(pair) for pair in corners if totals[pair] == max(totals.values())]}

print(json.dumps({"fixture": hashlib.sha256((here / "coordinate-floor-priorities.json").read_bytes()).hexdigest(),
                  "claims": [replay(c) for c in packet["claims"]]}, indent=2))
