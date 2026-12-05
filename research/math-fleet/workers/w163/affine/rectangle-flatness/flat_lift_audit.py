"""Exact GF(2) rank of partial rectangle flatness, and constructive gauge checks."""
from itertools import combinations
import json
import random


def rank(rows):
    pivots = {}
    for a in rows:
        while a:
            j = a.bit_length() - 1
            if j in pivots:
                a ^= pivots[j]
            else:
                pivots[j] = a
                break
    return len(pivots)


def audit(m, r, rng):
    n, h = 1 << m, 1 << r
    q = n // h
    edges = list(combinations(range(n), 2))
    idx = {e: i for i, e in enumerate(edges)}

    def bit(x, y):
        return 0 if x == y else 1 << idx[tuple(sorted((x, y)))]

    def rectangle(x, u, v):
        return bit(x, x ^ u) ^ bit(x ^ u, x ^ u ^ v) ^ bit(x ^ u ^ v, x ^ v) ^ bit(x ^ v, x)

    rk = rank(rectangle(x, 1 << i, v) for i in range(r) for x in range(n) for v in range(n))
    dim = n-q + q*(h-1-r) + q*(q-1)//2*h
    assert len(edges) - rk == dim, (m,r,rk,dim)

    all_rank = rank(rectangle(x,u,v) for u in range(1,h) for x in range(n) for v in range(n))
    all_dim = n-q + (h-1-r) + q*(q-1)//2*h
    assert len(edges)-all_rank == all_dim
    assert all_rank-rk == (q-1)*(h-1-r)

    # Independent basis for the predicted kernel: normalized cuts and
    # U-translation edge orbits other than basis edges.
    cut = [sum(bit(x,y) for y in range(n) if y != x) for x in range(n) if x % h]
    orbit = {}
    for x,y in edges:
        if x^y in [1<<i for i in range(r)]:
            continue
        key = (x//h,y//h,x^y)
        orbit[key] = orbit.get(key,0) ^ bit(x,y)
    basis = cut + list(orbit.values())
    assert len(basis) == rank(basis) == dim
    for _ in range(12):
        g = 0
        for b in basis:
            if rng.getrandbits(1):
                g ^= b
        def value(x,y):
            return int(bool(g & bit(x,y)))
        # Gauge via the least significant nonzero U-coordinate.
        p = [0]*n
        for x in range(n):
            lo = x % h
            if lo:
                y = x ^ (lo & -lo)
                p[x] = p[y] ^ value(x,y)
        def norm(x,y):
            return value(x,y)^p[x]^p[y]
        for x,y in edges:
            for i in range(r):
                b=1<<i
                assert norm(x,y)==norm(x^b,y^b)
                assert norm(x,x^b)==0
    return dict(m=m,r=r,edges=len(edges),rank=rk,kernel_dimension=dim,all_U_rank=all_rank,all_U_kernel_dimension=all_dim,gauge_checks=12)


def check_nonclosure():
    def g(x,y):
        return (x^y)==3 and x>=4 and y>=4
    def rect(x,u,v):
        return g(x,x^u)^g(x^u,x^u^v)^g(x^u^v,x^v)^g(x^v,x)
    flat = [u for u in range(8) if all(not rect(x,u,v) for x in range(8) for v in range(8))]
    assert 1 in flat and 2 in flat and 3 not in flat and rect(0,3,4)
    return flat


if __name__ == '__main__':
    rng = random.Random(161)
    rows = [audit(m,r,rng) for m in range(1,7) for r in range(m+1)]
    print(json.dumps({'status':'passed','rows':rows,'total_gauge_checks':sum(x['gauge_checks'] for x in rows),'counterexample_flat_directions':check_nonclosure()},indent=2))
