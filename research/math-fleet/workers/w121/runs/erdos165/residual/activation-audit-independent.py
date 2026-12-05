"""Independent finite audit of W121 activation window and reference-cut ranks.
Uses independent-set enumeration and Hall's subset criterion instead of the
first audit's rank dynamic program and explicit injection search. No Lean or
asymptotic verification claim. Run with Python 3.10+.
"""
from itertools import combinations
import json


def audit(max_n=6):
    counts = dict(maxN=max_n, graphs=0, maximumSets=0, vertexExtensionChecks=0,
                  forcedEdgeChecks=0, activationAtGap=0, activationOneLater=0,
                  firstStrictExample=None, referenceCuts=0, resilienceComparisons=0)
    for n in range(max_n + 1):
        full = (1 << n) - 1
        pairs = list(combinations(range(n), 2))
        triples = list(combinations(range(n), 3))
        for em in range(1 << len(pairs)):
            edges = {pair for i, pair in enumerate(pairs) if em >> i & 1}
            if any((i, j) in edges and (i, k) in edges and (j, k) in edges
                   for i, j, k in triples):
                continue
            counts['graphs'] += 1
            adj = [sum(1 << v for v in range(n)
                       if v != u and tuple(sorted((u, v))) in edges)
                   for u in range(n)]
            edge_masks = [(1 << u) | (1 << v) for u, v in edges]
            inds = sorted((m for m in range(1 << n)
                           if all(m & e != e for e in edge_masks)),
                          key=int.bit_count, reverse=True)
            a = inds[0].bit_count()
            ranks = [next(I.bit_count() for I in inds if I & W == I)
                     for W in range(1 << n)]
            delta = [min(n - W.bit_count() for W in range(1 << n)
                         if ranks[W] <= a - s) for s in range(a + 1)]
            gap = [a - next(I.bit_count() for I in inds if I >> x & 1)
                   for x in range(n)]
            for x, g in enumerate(gap):
                closed = adj[x] | (1 << x)
                assert g == a - 1 - ranks[full ^ closed]
                assert closed.bit_count() >= delta[g + 1]
                counts['vertexExtensionChecks'] += 1

            def hall(X, Y):
                sub = X
                while sub:
                    neighbors = 0
                    for v in range(n):
                        if sub >> v & 1:
                            neighbors |= adj[v]
                    if (neighbors & Y).bit_count() < sub.bit_count():
                        return False
                    sub = (sub - 1) & X
                return True

            for S in inds:
                if S.bit_count() != a:
                    break
                counts['maximumSets'] += 1
                for x in range(n):
                    xb = 1 << x
                    if S & xb:
                        continue
                    P = adj[x] & S
                    assert P
                    for u in range(n):
                        ub = 1 << u
                        if not P & ub:
                            continue
                        I = next(J for J in inds if J & xb and not J & ub
                                 and hall((J & ~S) & ~xb, (S & ~J) & ~ub))
                        rho = a - I.bit_count()
                        assert gap[x] <= rho <= gap[x] + 1
                        counts['forcedEdgeChecks'] += 1
                        if rho == gap[x]:
                            counts['activationAtGap'] += 1
                        else:
                            counts['activationOneLater'] += 1
                            if counts['firstStrictExample'] is None:
                                counts['firstStrictExample'] = dict(
                                    n=n, edges=sorted(edges), S=S, x=x, u=u,
                                    gap=gap[x], rho=rho)
                for T in range(1, S):
                    if T & S != T:
                        continue
                    R = S ^ T
                    A = T | sum(1 << v for v in range(n)
                                if not S >> v & 1 and adj[v] & S & ~T == 0)
                    B = R | sum(1 << v for v in range(n)
                                if not S >> v & 1 and adj[v] & S & ~R == 0)
                    assert A & B == 0
                    X = full ^ (A | B)
                    w = T.bit_count()
                    assert ranks[A] == w and ranks[B] == a - w
                    assert A.bit_count() + X.bit_count() >= delta[w]
                    assert B.bit_count() + X.bit_count() >= delta[a - w]
                    counts['referenceCuts'] += 1
                    counts['resilienceComparisons'] += 2
    counts['passed'] = True
    return counts


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2))
