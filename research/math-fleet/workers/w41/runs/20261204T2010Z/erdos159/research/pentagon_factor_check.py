"""Check the pentagon-factor construction using finite simple graphs and exact arithmetic.

Run with Python 3. No external packages or network access are required.
The full independence number is computed only on the small input and trimmed
graphs. The output graph's bound follows by restricting an independent set
to its five horizontal layers.
"""

from itertools import combinations
import json
import random


def edge(x, y):
    assert x != y
    return tuple(sorted((x, y)))


def neighbors(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n
        adj[x].add(y)
        adj[y].add(x)
    return adj


def no_triangles_or_squares(adj):
    for x, ns in enumerate(adj):
        seen = set()
        for y in ns:
            if ns & adj[y]:
                return False
            second = adj[y] - {x}
            if seen & second:
                return False
            seen |= second
    return True


def independence_number(adj):
    n = len(adj)
    for k in range(n, -1, -1):
        for s in combinations(range(n), k):
            subset = set(s)
            if all(not (adj[x] & subset) for x in s):
                return k
    raise AssertionError("empty subset failure")


def verify_vertical_load(m, layers, K, delta):
    """Count simple length-4 paths between the endpoints of every vertical edge."""
    horizontal = [neighbors(m, layer) for layer in layers]
    max_load = 0
    histogram = {}
    for i in range(5):
        j = (i+1) % 5
        for x in range(m):
            a, b = i*m+x, j*m+x
            observed = 0
            for q in K[a] - {b}:
                for r in K[q] - {a, b}:
                    # Each possible s completes exactly one simple a-q-r-s-b path.
                    observed += len((K[r] & K[b]) - {a,b,q,r})
            left, right = horizontal[i], horizontal[j]
            # Distinct horizontal neighbors imply positive distance; disjoint
            # relabelings rule out distance one in the opposite layer.
            expected = 1 + sum(bool(right[y] & right[x]) for y in left[x])
            expected += sum(bool(left[y] & left[x]) for y in right[x])
            assert observed == expected and observed <= 1 + 2*delta
            max_load = max(max_load, observed)
            histogram[observed] = histogram.get(observed, 0) + 1
    return max_load, histogram


def pack(m, source, forbidden, seed):
    """Swap a conflicting endpoint's image until the images avoid forbidden."""
    src, bad = neighbors(m, source), neighbors(m, forbidden)
    perm = list(range(m))
    random.Random(seed).shuffle(perm)
    inv = [0] * m
    for x, y in enumerate(perm):
        inv[y] = x
    conflicts = {(x, y) for x, y in source if perm[y] in bad[perm[x]]}
    initial = len(conflicts)
    swaps = 0
    while conflicts:
        x, y = min(conflicts)
        excluded = {x, y}
        for r in src[x]:
            excluded.update(inv[s] for s in bad[perm[r]])
        for s in bad[perm[x]]:
            excluded.update(src[inv[s]])
        z = next(i for i in range(m) if i not in excluded)
        affected = {edge(x, u) for u in src[x]} | {edge(z, u) for u in src[z]}
        before = len(conflicts)
        conflicts.difference_update(affected)
        px, pz = perm[x], perm[z]
        perm[x], perm[z], inv[px], inv[pz] = pz, px, z, x
        conflicts.update((i, j) for i, j in affected if perm[j] in bad[perm[i]])
        assert len(conflicts) < before
        swaps += 1
    out = {edge(perm[x], perm[y]) for x, y in source}
    assert len(out) == len(source) and out.isdisjoint(forbidden)
    return out, initial, swaps


def check(name, n, edges):
    adj = neighbors(n, edges)
    assert no_triangles_or_squares(adj) and n >= 1
    # d <= 2*(sqrt(n)+1) exactly, with no rounding of sqrt(n).
    kept = [v for v in range(n) if max(0, len(adj[v]) - 2)**2 <= 4*n]
    h = len(kept)
    relabel = {v:i for i, v in enumerate(kept)}
    trimmed = {edge(relabel[x], relabel[y]) for x, y in edges if x in relabel and y in relabel}
    trimmed_adj = neighbors(h, trimmed)
    delta = max(map(len, trimmed_adj), default=0)
    assert 2*h >= n and delta**2 <= 32*h
    m = 256*h
    A = {(t*h+x, t*h+y) for x, y in trimmed for t in range(256)}
    assert m > 4*delta**2 + 2
    B, b0, bs = pack(m, A, A, 159)
    C, c0, cs = pack(m, A, A|B, 159159)
    layers = [A, B, A, B, C]
    output = {(i*m+x, i*m+y) for i, L in enumerate(layers) for x, y in L}
    for x in range(m):
        for i in range(5):
            output.add(edge(i*m+x, ((i+1)%5)*m+x))
    K = neighbors(5*m, output)
    assert no_triangles_or_squares(K)
    for x in range(m):
        for i in range(5):
            assert ((i+1)%5)*m+x in K[i*m+x]
    max_load, loads = verify_vertical_load(m, layers, K, delta)
    assert 5*m >= n
    alpha, alpha_trimmed = independence_number(adj), independence_number(trimmed_adj)
    assert alpha_trimmed <= alpha
    return {"graph": name, "input_order": n, "alpha_input": alpha, "kept": h,
            "max_degree_trimmed": delta, "copies_per_layer": 256, "output_order": 5*m,
            "pentagons_in_factor": m, "alpha_output_upper_bound": 1280*alpha_trimmed,
            "initial_conflicts": [b0, c0], "swaps": [bs, cs],
            "triangles_and_squares_absent": True, "vertical_load_max": max_load,
            "vertical_load_histogram": loads, "vertical_load_formula_checks": 5*m}


def cycle(n):
    return {edge(i, (i+1)%n) for i in range(n)}


if __name__ == "__main__":
    petersen = cycle(5) | {edge(i+5, (i+2)%5+5) for i in range(5)} | {(i,i+5) for i in range(5)}
    tests = [("singleton", 1, set()), ("seven-cycle", 7, cycle(7)),
             ("Petersen", 10, petersen), ("sixteen-vertex star", 16, {(0,i) for i in range(1,16)})]
    print(json.dumps([check(*t) for t in tests], indent=2))
