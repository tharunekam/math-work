"""Exact partition polynomial, independence number, and hub-transfer checks."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


def independent_polynomial(graph, allowed=None):
    """Delete a vertex or occupy it and delete its closed neighborhood."""
    @lru_cache(None)
    def go(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        rest = mask ^ bit
        v = bit.bit_length()-1
        absent = go(rest)
        present = go(rest & ~graph[v])
        out = [0]*max(len(absent), 1+len(present))
        for j, a in enumerate(absent):
            out[j] += a
        for j, a in enumerate(present):
            out[j+1] += a
        return tuple(out)
    return go((1 << len(graph))-1 if allowed is None else allowed)


def evaluate(poly, x):
    return sum(a*x**j for j, a in enumerate(poly))


def lift(H, N, d):
    h = len(H)
    G = [0]*(h*(N+d))
    def edge(u, v):
        G[u] |= 1 << v
        G[v] |= 1 << u
    for k in range(N):
        for u in range(h):
            for v in range(u):
                if H[u] >> v & 1:
                    edge(h*k+u, h*k+v)
            for i in range(d):
                edge(h*k+u, h*N+d*u+i)
    return G


def test_base(H, N, d):
    h = len(H)
    base = independent_polynomial(H)
    lifted = independent_polynomial(lift(H, N, d))
    assert len(lifted)-1 == d*h + max(N-d, 0)*(len(base)-1)
    # Interpolation: matching on more than deg Z evaluation points proves integer polynomial equality.
    for x in range(h*(N+d)+1):
        rhs = sum(((1+x)**d-1)**(h-allowed.bit_count())
                  *evaluate(independent_polynomial(H, allowed), x)**N
                  for allowed in range(1 << h))
        assert rhs == evaluate(lifted, x)
    for x in (Q(1, 2), Q(1), Q(2)):
        Z0 = evaluate(base, x)**N
        Z = evaluate(lifted, x)
        ratio_bad = max(Q(evaluate(independent_polynomial(H, ((1 << h)-1) ^ (1 << v)), x),
                          evaluate(base, x)) for v in range(h))
        assert 1-Z0/Z <= ((1+x)**(d*h)-1)*ratio_bad**N


def cyclic(n, ds):
    return [sum(1 << j for j in range(n) if min((i-j) % n, (j-i) % n) in ds)
            for i in range(n)]


if __name__ == '__main__':
    tests = 0
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            G = [0]*n
            for i,(a,b) in enumerate(edges):
                if mask >> i & 1:
                    G[a] |= 1 << b
                    G[b] |= 1 << a
            for N,d in ((1,1), (2,1), (1,2), (2,2), (3,1)):
                test_base(G, N, d)
                tests += 1
    C = cyclic(35, {1,7,11,16})
    assert all(not (C[i] & C[j]) for i, j in combinations(range(35), 2) if C[i] >> j & 1)
    poly = independent_polynomial(C)
    ratio = Q((len(poly)-1)*sum(poly), sum(j*b for j,b in enumerate(poly)))
    print(f'{tests} labeled base/parameter triples passed, including both N<d and N>d.')
    print(f'Kalbfleisch size counts: {poly}')
    print(f'Uniform Z={sum(poly)}, total size={sum(j*b for j,b in enumerate(poly))}, ratio={ratio}')
    assert ratio == Q(197136, 137585)
