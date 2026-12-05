"""Check the leave-graph identity by direct enumeration of simple cycles."""
from collections import Counter
from itertools import combinations
import json
from math import comb


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    return adj


def edges(adj):
    return [(u, v) for u, nb in enumerate(adj) for v in nb if u < v]


def triangles(adj):
    return [(i, j, k) for i, j in edges(adj) for k in adj[i] & adj[j] if j < k]


def cycles_six(adj):
    counts = [0] * len(adj)
    def walk(path):
        v = path[-1]
        if len(path) == 6:
            if path[0] in adj[v] and path[1] < v:
                for i in path:
                    counts[i] += 1
            return
        for w in adj[v]:
            if w > path[0] and w not in path:
                walk(path + [w])
    for v in range(len(adj)):
        walk([v])
    return counts


def check(adj):
    n = len(adj)
    degrees = {len(nb) for nb in adj}
    if len(degrees) != 1:
        return None
    k, = degrees
    pairs = list(combinations(range(n), 2))
    if any(len(adj[u] & adj[v]) > 1 for u, v in pairs):
        return None
    r = n - 1 - k * (k - 1)
    leave = graph(n, [(u, v) for u, v in pairs if not adj[u] & adj[v]])
    assert all(len(nb) == r for nb in leave)
    tri, missing = triangles(adj), triangles(leave)
    t = Counter(x for triangle in tri for x in triangle)
    d = Counter(x for triangle in missing for x in triangle)
    c = cycles_six(adj)
    B = r*r - (k*k-k+1)*r + k*(k-1)**3
    for v in range(n):
        peripheral = sum(t[w]-1 for T in tri if v in T for w in T if w != v)
        assert 2*(c[v]+t[v]+d[v]+4*comb(t[v], 2)+2*peripheral) == B
        assert (c[v]+t[v]+d[v]-B//2) % 2 == 0
        if k % 2 == 0:
            h = k//2
            assert 2*c[v] >= k*(k-1)*((k-1)**2-r)-2*h-12*h*(h-1)
    c6, rem = divmod(sum(c), 6)
    assert rem == 0
    bowties = sum(comb(t[v], 2) for v in range(n))
    assert 12*c6+24*bowties+6*(len(tri)+len(missing)) == n*B
    return {"n": n, "k": k, "r": r, "triangles": len(tri), "leave_triangles": len(missing),
            "bowties": bowties, "six_cycles": c6, "per_vertex": [min(c), max(c)]}


def petersen():
    e = [(i,(i+1)%5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
    return graph(10, e + [(i,5+i) for i in range(5)])


def line_graph(adj):
    e = [set(pair) for pair in edges(adj)]
    return graph(len(e), [(i, j) for i, j in combinations(range(len(e)), 2) if e[i] & e[j]])


def projective_plane_incidence_3():
    pts = [(1, y, z) for y in range(3) for z in range(3)]
    pts += [(0, 1, z) for z in range(3)] + [(0, 0, 1)]
    return graph(26, [(i, 13+j) for i, u in enumerate(pts) for j, v in enumerate(pts)
                      if sum(a*b for a, b in zip(u, v)) % 3 == 0])


def join_by_edge_swap(a, b):
    off = len(a)
    ea, eb = edges(a), [(u+off, v+off) for u, v in edges(b)]
    i, j = ea.pop(0)
    k, l = eb.pop(0)
    return graph(len(a)+len(b), ea+eb+[(i, k), (j, l)])


def main():
    counts = {}
    for n in range(1,7):
        e = list(combinations(range(n),2))
        count = 0
        for mask in range(1 << len(e)):
            g = graph(n, [p for i, p in enumerate(e) if (mask >> i) & 1])
            count += (check(g) is not None)
        counts[n] = count
    p = petersen()
    lp = line_graph(p)
    inc = projective_plane_incidence_3()
    examples = {name: check(adj) for name, adj in [
        ("Petersen",p), ("line graph of Petersen",lp), ("PG(2,3) incidence",inc),
        ("edge swap joins line graph and incidence graph",join_by_edge_swap(lp,inc))]}
    assert all(val is not None for val in examples.values())
    mod_checks = 0
    for k in range(60):
        s = k*k-k+1
        for r in range(60):
            B = r*r-s*r+k*(k-1)**3
            assert B % 2 == 0 and (s+r)*B % 6 == 0
            mod_checks += 1
    print(json.dumps({"labeled_graphs": counts, "examples": examples,
                      "residue_pairs": mod_checks}, indent=2))


if __name__ == "__main__":
    main()
