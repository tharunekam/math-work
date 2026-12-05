#!/usr/bin/env python3
"""Exact integer replay of a sparse-empty, expensive-coordinate family."""
import json
import sys
from itertools import combinations


def build(r):
    m = (1 << r) - 1
    q = 1 << m
    # Hamming syndrome, column d+1 for coordinate d.
    synd = [0] * q
    for x in range(1, q):
        bit = x & -x
        synd[x] = synd[x ^ bit] ^ bit.bit_length()
    centers = {x for x in range(q) if synd[x] == 0}
    C = len(centers)
    assert C * (m + 1) == q
    phase = [1] * q
    def sign(x, d):
        return (-1) ** ((x & ((1 << d) - 1)).bit_count() % 2)
    for x in range(q):
        if synd[x]:
            d = synd[x] - 1
            c = x ^ (1 << d)
            assert c in centers
            phase[x] = sign(c, d)
    # Site axes 0,...,m-1 = Hamming cube, m = j, m+1 = i.
    n = m + 2
    N = 1 << n
    E = [bytearray(N) for _ in range(n)]
    def add(x, d):
        E[d][x] = E[d][x ^ (1 << d)] = 1
    for x in range(q):
        for d in range(m):
            if x & (1 << d):
                continue
            y = x ^ (1 << d)
            star = x in centers or y in centers
            pos = sign(x, d) * phase[x] * phase[y] == 1
            assert not star or pos
            for j in (0, 1):
                if pos:
                    add(x | (j << m), d)
                if not pos or star:
                    add(x | (j << m) | (1 << (m + 1)), d)
        if x not in centers:
            a = x.bit_count() % 2
            add(x | (a << (m + 1)), m)
            for j in (0, 1):
                add(x | (j << m), m + 1)
    def census():
        counts = [0] * 5
        empty = []
        for a, b in combinations(range(n), 2):
            for x in range(N):
                if x & ((1 << a) | (1 << b)):
                    continue
                k = E[a][x] + E[b][x] + E[a][x ^ (1 << b)] + E[b][x ^ (1 << a)]
                counts[k] += 1
                if k == 0:
                    empty.append((x, a, b))
        return counts, empty
    e = sum(map(sum, E)) // 2
    assert e == (m + 3) * q + (2 * m - 3) * C
    counts, empty = census()
    assert counts[4] == 0
    assert empty == [(x, m, m + 1) for x in sorted(centers)]
    # Extract L and Z from the actual frozen facets. Verify exact masks.
    siteN = 2 * q
    L, Z = set(), set()
    for d in range(m + 1):
        for x in range(siteN):
            if x & (1 << d):
                continue
            y = x ^ (1 << d)
            a, b = E[d][x], E[d][x | siteN]
            if a and b:
                L.add((x, y))
            elif not a and not b:
                Z.add((x, y))
    def edge(x, y):
        return (min(x, y), max(x, y))
    expectedL = {edge(c | (j << m), (c ^ (1 << d)) | (j << m)) for c in centers for j in (0, 1) for d in range(m)}
    assert L == expectedL
    assert Z == {(c, c | q) for c in centers}
    T = {x for x in range(siteN) if E[m+1][x]}
    assert T == {x for x in range(siteN) if (x % q) not in centers}
    # Matching of L with two edges per codeword; center cover provides upper bound.
    ML = [edge(c | (j << m), (c ^ 1) | (j << m)) for c in centers for j in (0, 1)]
    assert len({v for ab in ML for v in ab}) == 2 * len(ML)
    assert all(ab in L for ab in ML)
    assert all((a % q in centers) or (b % q in centers) for a, b in L)
    # Explicit perfect matching of R, given by actual directed paths.
    usedU, usedV = set(), set()
    for c in sorted(centers):
        u, v = c, c | q
        if u.bit_count() % 2:
            u, v = v, u
        paths = [[u, u ^ 1], [v ^ 1, v]]
        paths += [[v ^ (1 << d), v, u, u ^ (1 << d)] for d in range(1, m)]
        for path in paths:
            assert path[0].bit_count() % 2 == 0 and path[-1].bit_count() % 2 == 1
            assert path[0] not in usedU and path[-1] not in usedV
            usedU.add(path[0]); usedV.add(path[-1])
            for a, b in zip(path, path[1:]):
                assert edge(a,b) in (L if a.bit_count() % 2 == 0 else Z)
    assert len(usedU) == len(usedV) == q
    # Any covered crossing set has at most q edges by this matching;
    # the even parity class attains q, directly check constraints.
    P = {x for x in range(siteN) if x.bit_count() % 2 == 0}
    assert len(P) == q
    assert all(not(a in P and b in P) for a,b in L)
    assert all(a in P or b in P for a,b in Z)
    assert len(T) - len(P) == (m-1)*C
    # The alternative direction j permits an improving repair, so this is not a global optimizer.
    for c in centers:
        add(c | ((c.bit_count()%2) << (m+1)), m)
    improved, improved_empty = census()
    assert improved[4] == 0 and not improved_empty
    assert sum(map(sum,E))//2 == e+C
    return dict(r=r,n=n,centers=C,edges=e,ambient_edges=n*N//2,face_counts=counts,
                crossing_optimum=len(T),covered_crossing_optimum=len(P),matching_L=len(ML),matching_R=len(usedU),
                penalty=len(T)-len(P),improving_j_edges=e+C,improved_face_counts=improved)

if __name__ == '__main__':
    print(json.dumps([build(r) for r in map(int, sys.argv[1:] or ['2','3'])], indent=2))
