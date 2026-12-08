"""Check leave-cut identities directly on labelled C4-free simple graphs."""
from itertools import combinations
import json

def check(neighbors):
    n = len(neighbors)
    vertices = tuple(range(n))
    leave = [0] * n
    for a, b in combinations(vertices, 2):
        common = (neighbors[a] & neighbors[b]).bit_count()
        if common > 1:
            return None
        if common == 0:
            leave[a] |= 1 << b
            leave[b] |= 1 << a
    weight = [l.bit_count() - g.bit_count() + 1 for g, l in zip(neighbors, leave)]
    total = sum(weight)
    mask = (1 << n) - 1
    closed = 0
    has_isolated_side = False
    for s in range(mask + 1):
        p = s.bit_count()
        q = n - p
        hs = sum(weight[v] for v in vertices if s >> v & 1)
        boundary = sum((leave[v] & (mask ^ s)).bit_count() for v in vertices if s >> v & 1)
        energy = 0
        for g in neighbors:
            a = (g & s).bit_count()
            b = g.bit_count() - a
            energy += (q*a - p*b) ** 2
        assert n*n*boundary == q*q*hs + p*p*(total-hs) + energy
        if 0 < p < n and boundary == 0:
            has_isolated_side = True
            if hs >= 0 and total > 0:
                assert p > q
                closed += 1
    return closed, total, has_isolated_side

by_order = []
example = None
for n in range(1, 7):
    pairs = list(combinations(range(n), 2))
    count = nontrivial = cuts = 0
    for word in range(1 << len(pairs)):
        g = [0]*n
        for i, (u,v) in enumerate(pairs):
            if word >> i & 1:
                g[u] |= 1 << v
                g[v] |= 1 << u
        result = check(g)
        if result is None:
            continue
        closed, total, disconnected = result
        count += 1
        cuts += 1 << n
        nontrivial += closed
        if example is None and disconnected and closed:
            example = dict(order=n, graph_edges=[pair for i,pair in enumerate(pairs) if word >> i & 1],surplus=total)
    by_order.append(dict(order=n,graphs=count,cuts_checked=cuts,proper_closed_cuts_triggering_majority=nontrivial))
print(json.dumps(dict(by_order=by_order, total_graphs=sum(r['graphs'] for r in by_order),total_cuts=sum(r['cuts_checked'] for r in by_order),nontrivial_example=example),indent=2))
