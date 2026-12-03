"""Replay an integral minor for the actual three-factor Moore join (6, 10, 15).

Forest rows are the unique intersection ridges of the endpoint facet pairs
recorded in the digest. Their here-defined ordering is deterministic.
No external packages or floating-point arithmetic are used.
"""
from collections import defaultdict, deque
from hashlib import sha256
from itertools import product
import json
from math import prod
from struct import pack


def factor(degree, remove_cap):
    upper_size = 3 * degree
    apex = 3 + upper_size
    facets = []
    for index in range(upper_size):
        nxt = (index + 1) % upper_size
        lo, low_next = index % 3, nxt % 3
        hi, high_next = 3 + index, 3 + nxt
        facets.extend(tuple(sorted(tri)) for tri in [
            (hi, high_next, low_next), (hi, lo, low_next), (apex, hi, high_next)
        ])
    assert len(facets) == len(set(facets))
    fixed = [tri for tri in facets if remove_cap and apex in tri]
    fixed_edges = {tuple(x for x in tri if x != apex) for tri in fixed}
    assert len(fixed_edges) == len(fixed)
    live = [tri for tri in facets if not (remove_cap and apex in tri)]
    incidence = defaultdict(list)
    for i, tri in enumerate(live):
        for j in range(3):
            incidence[tri[:j] + tri[j + 1:]].append((i, (-1) ** j))
    adj = [[] for tri in live]
    signed = {}
    for edge, ridge in incidence.items():
        if max(edge) <= 2 or edge in fixed_edges or len(ridge) == 1:
            continue
        (left, a), (right, b) = ridge
        adj[left].append(right)
        adj[right].append(left)
        signed[left, right] = signed[right, left] = -a * b
    for neighbors in adj:
        neighbors.sort()
    orient = {0: 1}
    queue = deque([0])
    while queue:
        here = queue.popleft()
        for there in adj[here]:
            proposed = signed[here, there] * orient[here]
            if there in orient:
                assert orient[there] == proposed
            else:
                orient[there] = proposed
                queue.append(there)
    assert len(orient) == len(live)
    branch = incidence[0, 1]
    assert len(branch) == degree
    assert len({orient[i] * sign for i, sign in branch}) == 1
    assert (0, 1) not in fixed_edges
    marks = {i for i, _ in branch}
    root = min(set(range(len(live))) - marks)
    return dict(adj=adj, marks=marks, root=root, facets=len(facets),
                vertices=apex + 1, cap_pivots=len(fixed))


def unimodular_counts(degrees):
    v = list(degrees)
    edits = []
    while min(v) != max(v):
        a, b = v.index(max(v)), v.index(min(v))
        v[a] -= v[b]
        edits.append((a, b))
    assert min(v) == 1
    k = len(v)
    u = [[int(i == j) for j in range(k)] for i in range(k)]
    for a, b in reversed(edits):
        u[a] = [x + y for x, y in zip(u[a], u[b])]
    assert [sum(row) for row in u] == list(degrees)
    return u


def growth_times(f, quotas):
    adj, root, marks = f["adj"], f["root"], f["marks"]
    never = len(quotas) + 1
    born = [never] * len(adj)
    born[root] = 0
    for j, quota in enumerate(quotas, start=1):
        for _ in range(quota):
            parent = {i: None for i, t in enumerate(born) if t <= j}
            queue = deque(parent)
            while queue:
                here = queue.popleft()
                if here in marks and born[here] == never:
                    break
                for there in adj[here]:
                    if there not in parent:
                        parent[there] = here
                        queue.append(there)
            else:
                raise AssertionError("missing mark")
            while born[here] == never:
                born[here] = j
                here = parent[here]
    assert all(born[i] != never for i in marks)
    return born


def run():
    degrees = (6, 10, 15)
    k = len(degrees)
    fs = [factor(d, i == k - 1) for i, d in enumerate(degrees)]
    u = unimodular_counts(degrees)
    times = [growth_times(f, row) for f, row in zip(fs, u)]
    sizes = [len(f["adj"]) for f in fs]
    strides = [prod(sizes[i + 1:]) for i in range(k)]
    total = prod(sizes)
    colors = bytearray()
    for coords in product(*(range(n) for n in sizes)):
        birth = max(t[c] for t, c in zip(times, coords))
        colors.append(max(1, birth) if birth <= k else 0)
    assert len(colors) == total

    def neighbors(a):
        for f, n, step in zip(fs, sizes, strides):
            coord = (a // step) % n
            for new_coord in f["adj"][coord]:
                yield a + (new_coord - coord) * step

    digest = sha256()
    counts = [0] * (k + 1)

    def edge(a, b):
        assert colors[a] == colors[b] and colors[a] > 0
        digest.update(pack("<II", min(a, b), max(a, b)))
        counts[colors[a]] += 1

    # Extend each initially colored shell to the full Cartesian graph.
    queue = deque(i for i in range(total) if colors[i])
    while queue:
        a = queue.popleft()
        for b in neighbors(a):
            if colors[b] == 0:
                colors[b] = colors[a]
                queue.append(b)
    assert 0 not in colors

    # Build and verify a spanning tree on each resulting part.
    seen = bytearray(total)
    for j in range(1, k + 1):
        start = colors.index(j)
        seen[start] = 1
        queue = deque([start])
        while queue:
            a = queue.popleft()
            for b in neighbors(a):
                if not seen[b] and colors[b] == j:
                    seen[b] = 1
                    queue.append(b)
                    edge(a, b)
        assert counts[j] == colors.count(j) - 1
    assert all(seen)

    # Count the actual common-sign ridge coefficients in the tree quotient.
    roots = [f["root"] for f in fs]
    center = sum(c * step for c, step in zip(roots, strides))
    residual = [[0] * k for _ in range(k)]
    for i, f in enumerate(fs):
        for c in f["marks"]:
            point = center + (c - roots[i]) * strides[i]
            residual[i][colors[point] - 1] += 1
    assert residual == u
    (a, b, c), (d, e, f), (g, h, i) = residual
    determinant = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    assert determinant == 1
    old = prod(t["facets"] for t in fs)
    cap_count = prod(t["facets"] for t in fs[:-1]) * fs[-1]["cap_pivots"]
    assert sum(counts) + k + cap_count == old
    return dict(degrees=degrees, vertices=sum(t["vertices"] for t in fs),
                dimension=3 * k - 1, old_top_simplices=old, cap_pivots=cap_count,
                active_facets=total, factor_active_counts=sizes,
                residual=residual, residual_det=determinant,
                tree_edges_per_part=counts[1:], forest_pair_order_sha256=digest.hexdigest(),
                absolute_full_minor_determinant=1)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
