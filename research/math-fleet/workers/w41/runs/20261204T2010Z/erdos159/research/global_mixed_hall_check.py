#!/usr/bin/env python3
"""Exact finite checks of private-representative Hall restrictions and zero-support bounds."""
import itertools
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

import skeptic_exhaustive as base


def subsets(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


def mask(items):
    return sum(1 << i for i in items)


def has_matching(vertices, neighbors):
    vertices = sorted(vertices, key=lambda v: neighbors[v].bit_count())
    def fill(i, used):
        if i == len(vertices):
            return True
        return any(fill(i + 1, used | (1 << a))
                   for a in base.bits(neighbors[vertices[i]] & ~used))
    return fill(0, 0)


def check_graph(adj, counts):
    n = len(adj)
    assert base.c4_free(adj)
    counts["graphs"] += 1
    _, winners = base.maximum_independent_sets(adj)
    for I in winners:
        counts["maximum_sets"] += 1
        supports = {q: adj[q] & I for q in range(n) if not I >> q & 1}
        private = {v: [q for q, s in supports.items() if s == 1 << v]
                   for v in base.bits(I)}
        J = mask(v for v in private if private[v])
        Z = I ^ J
        mixed = mask(q for q,s in supports.items() if s & J and s & Z)
        roots = list(base.bits(J))
        for selected in itertools.product(*(private[v] for v in roots)):
            reps = dict(zip(roots, selected))
            for K in subsets(mixed):
                if not K or not base.independent(adj,K):
                    continue
                counts["independent_mixed_sets_with_selector"] += 1
                used = 0
                for q in base.bits(K):
                    used |= supports[q]
                R = used & J
                touched = mask(v for v in base.bits(R) if adj[reps[v]] & K)
                best_cost = R.bit_count()
                for L in subsets(R & ~touched):
                    if not base.independent(adj,mask(reps[v] for v in base.bits(L))):
                        continue
                    counts["matching_checks"] += 1
                    best_cost = min(best_cost,(R & ~L).bit_count())
                    N = {q: supports[q] & ~L for q in base.bits(K)}
                    assert has_matching(base.bits(K),N)
                    h = {q: 1+(7*q+3)%11 for q in base.bits(K)}
                    budget = sum(max([h[q] for q in base.bits(K) if N[q] >> v & 1]+[0])
                                 for v in base.bits(used & ~L))
                    assert sum(h.values()) <= budget
                assert K.bit_count() <= (used & Z).bit_count()+best_cost
        groups = {}
        for q,s in supports.items():
            d = (s & Z).bit_count()
            if d:
                groups.setdefault(d,[]).append(q)
        for d,B in groups.items():
            counts["uniform_zero_strata"] += 1
            m,j,z = len(B),J.bit_count(),Z.bit_count()
            assert (m <= (d+1)*64*j*j or
                    m**(d+1) <= (d+1)**(d+1)*(8*z)**(2*d))
            colors = []
            for v in B:
                color = next((C for C in colors if not any((adj[v] >> w & 1)
                            and (supports[v] & supports[w] & Z) for w in C)),None)
                if color is None:
                    colors.append([v])
                else:
                    color.append(v)
            assert len(colors) <= d+1
            W = max(colors,key=len)
            E = [(v,w) for v,w in itertools.combinations(W,2) if adj[v] >> w & 1]
            assert all(not (supports[v] & supports[w] & Z) for v,w in E)
            for t in (Fraction(1,4), Fraction(1,2), Fraction(3,4), Fraction(1)):
                assert len(W)*t**d-len(E)*t**(2*d) <= j+z*t
                counts["exact_polynomial_checks"] += 1


def check_example(extra):
    adj = base.graph(7,[(0,3),(0,4),(1,4),(1,5),(2,5),(2,6),extra])
    I, K, Z = mask([0,1,2]),mask([4,5]),mask([1])
    assert base.c4_free(adj) and I in base.maximum_independent_sets(adj)[1]
    assert base.independent(adj,K)
    assert all(not (adj[q] >> p & 1) for q,p in [(4,3),(5,6)])
    touched = sum(bool(adj[p] & K) for p in [3,6])
    cover = int(bool(adj[3] >> 6 & 1) and touched == 0)
    assert K.bit_count() == Z.bit_count()+touched+cover
    return adj,{"outside_vertices":K.bit_count(),"zero_neighbors":Z.bit_count(),
                "touched_roots":touched,"cover":cover}


def main():
    counts = Counter()
    by_order = Counter()
    def visit(adj):
        if adj:
            check_graph(adj,counts)
            by_order[len(adj)] += 1
        if len(adj)<6:
            for child in base.extensions(adj):
                visit(child)
    visit(())
    cases = {}
    for name,extra in (("cover_term",(3,6)),("touched_term",(4,6))):
        adj,cases[name] = check_example(extra)
        check_graph(adj,counts)
    print(json.dumps({"exhaustive_graphs_by_order":dict(by_order),"additional_graphs":2,
                      "counts":dict(counts),"examples":cases,
                      "dependency_sha256":sha256(Path(base.__file__).read_bytes()).hexdigest()},
                     sort_keys=True,indent=2))


if __name__=="__main__":
    main()

