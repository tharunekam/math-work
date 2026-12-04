#!/usr/bin/env python3
"""Exact finite checks for the polarity-deletion local-optimum family."""
import collections
import hashlib
import json
from pathlib import Path

POLY = {8: 0b1011, 16: 0b10011, 32: 0b100101}


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph(q, poly, deleted):
    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return c
    # First nonzero coordinate equals one; all projective points are unique.
    points = [(1, y, z) for y in range(q) for z in range(q)]
    points += [(0, 1, z) for z in range(q)] + [(0, 0, 1)]
    pts = [p for p in points if p not in deleted]
    table = [[mul(a, b) for b in range(q)] for a in range(q)]
    def polar(u, v):
        x, y, z = u
        a, b, c = v
        return table[x][a] ^ table[y][c] ^ table[z][b]
    # Check field inverses, distributivity follows from the XOR shift algorithm.
    assert all(1 in table[a] for a in range(1, q))
    n = len(pts)
    adj = [0] * n
    for i, u in enumerate(pts):
        for j in range(i):
            if polar(u, pts[j]) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return pts, adj, polar


def verify(adj):
    n = len(adj)
    allv = (1 << n) - 1
    two = []
    deg = [a.bit_count() for a in adj]
    for i, row in enumerate(adj):
        seen = 0
        for k in bits(row):
            z = adj[k] & ~(1 << i)
            assert not seen & z, ('C4', i, k)
            seen |= z
        two.append(seen)
    E = [allv ^ (two[i] | (1 << i)) for i in range(n)]
    # Independent direct common-neighbor checks and exact three-path count.
    minpath, count = n, 0
    for i in range(n):
        for j in range(i):
            codeg = (adj[i] & adj[j]).bit_count()
            assert codeg <= 1
            assert bool(E[i] & (1 << j)) == (codeg == 0)
            if not adj[i] & (1 << j):
                paths = (adj[i] & two[j]).bit_count()
                direct = sum(bool(adj[k] & adj[j]) for k in bits(adj[i]))
                assert paths == direct
                minpath = min(minpath, paths)
                count += 1
    return deg, E, minpath, count


def has_clique(adj, candidates, need):
    """Exact clique test; greedily colored independent sets bound clique size."""
    if need <= 0:
        return True
    if candidates.bit_count() < need:
        return False
    order, colors, rest, color = [], [], candidates, 0
    while rest:
        color += 1
        avail = rest
        while avail:
            bit = avail & -avail
            v = bit.bit_length() - 1
            order.append(v)
            colors.append(color)
            rest ^= bit
            avail &= ~(bit | adj[v])
    for v, color in zip(reversed(order), reversed(colors)):
        if color < need:
            return False
        bit = 1 << v
        if has_clique(adj, candidates & adj[v], need - 1):
            return True
        candidates ^= bit
    return False


def check(q, poly):
    L = {(1, y, 1) for y in range(q)} | {(0, 1, 0)}
    A = {(0, 1, z) for z in range(q)} | {(0, 0, 1)}
    p, p0 = (1, 1, 0), (1, 0, 0)
    D = L | {p}
    pts, adj, polar = graph(q, poly, D)
    n = len(pts)
    deg, E, minpath, nonedges = verify(adj)
    assert n == q*q-1 and collections.Counter(deg) == {q-1:q, q:n-q}
    assert minpath >= q-3
    groups = []
    for v in pts:
        z = [z for z in L if polar(v, z) == 0]
        assert len(z) == 1
        groups.append(z[0])
    assert set(collections.Counter(groups).values()) == {q-1}
    # Complete defect classification, not just upper bounds on local cliques.
    for i, v in enumerate(pts):
        for j in range(i):
            cross_star = bool(adj[i] & (1 << j)) and (v[0] == 0 or pts[j][0] == 0)
            same_group = groups[i] == groups[j]
            assert not (cross_star and same_group)
            assert bool(E[i] & (1 << j)) == (same_group or cross_star)
    # After deleting u, E gets exactly the additional clique on N_G(u).
    # A new neighborhood of u must be a clique in this exact defect graph.
    for u in range(n):
        B = adj[u]
        rem = ((1 << n)-1) ^ (1 << u)
        e = [(row | (B & ~(1 << v) if B & (1 << v) else 0)) & rem
             for v, row in enumerate(E)]
        assert not has_clique(e, rem, deg[u]+1), ('one-vertex improvement', q, u)
    # q-regular same-order competitor from deleting the absolute line and pole.
    _, comp, _ = graph(q, poly, A | {p0})
    comp_deg, _, _, _ = verify(comp)
    assert set(comp_deg) == {q}
    assert sum(comp_deg)-sum(deg) == q
    # Two-center exchange: restore a matched nonabsolute pair R on L and
    # delete one absolute and an adjacent nonabsolute (not p0),
    # both with L-neighbors outside R.
    R = next({x,y} for x in sorted(L) for y in sorted(L)
             if x < y and x[0] != 0 and y[0] != 0 and polar(x,y) == 0)
    U = next({a,b} for a in sorted(A-L) for b in pts
             if b[0] != 0 and b != p0 and polar(a,b) == 0
             and all(polar(v,z) != 0 for v in (a,b) for z in R))
    assert len(U) == 2
    pts2, adj2, _ = graph(q, poly, (D-R)|U)
    deg2, _, minpath2, _ = verify(adj2)
    assert min(deg2) >= q-1 and sum(deg2) == sum(deg)+2
    i2 = {v:i for i,v in enumerate(pts2)}
    fixed = [v for v in pts if v not in U]
    old_i = {v:i for i,v in enumerate(pts)}
    for i, v in enumerate(fixed):
        for w in fixed[:i]:
            assert bool(adj[old_i[v]] & (1 << old_i[w])) == bool(adj2[i2[v]] & (1 << i2[w]))
    return {'q':q,'order':n,'min_degree':min(deg),'max_degree':max(deg),
            'edges':sum(deg)//2,'nonedges_checked':nonedges,'min_three_paths':minpath,
            'one_vertex_neighborhood_clique_tests':n,'larger_competitor_edges':sum(comp_deg)//2,
            'two_center_exchange_edges':sum(deg2)//2,'two_center_min_degree':min(deg2),
            'two_center_min_three_paths':minpath2,
            'restored_points':sorted(R),'removed_points':sorted(U)}


if __name__ == '__main__':
    out = {'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'checks':[check(q,p) for q,p in POLY.items()],
           'scope':'Finite exact adjacency/codegree/path/clique tests; not Lean and not a root proof.'}
    print(json.dumps(out, indent=2))
