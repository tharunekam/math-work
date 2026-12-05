#!/usr/bin/env python3
"""Exact finite checks for opposite-set star extraction and the order bound."""

from collections import Counter
from functools import cache
from itertools import combinations
import json

from pentagon_branch_check import (generalized_petersen, length_nine_example,
                                   make_graph, small_graphs, vertices)


def template(k):
    edges = [(0, 1)]
    for j in range(k+1):
        l, w, r = 2+3*j, 3+3*j, 4+3*j
        edges += [(0, l), (l, w), (w, r), (r, 1)]
        if j:
            edges.append((3, w))
    return make_graph(3*k+5, edges)


def check(adj, counts):
    n = len(adj)
    full = (1 << n)-1
    assert all((adj[u] & adj[v]).bit_count() <= 1 and
               (not (adj[u] & (1 << v)) or not (adj[u] & adj[v]))
               for u,v in combinations(range(n), 2))

    @cache
    def alpha(S):
        if not S:
            return 0
        v = max(vertices(S), key=lambda w: (S & adj[w]).bit_count())
        rem = S ^ (1 << v)
        return max(alpha(rem), 1+alpha(rem & ~adj[v]))

    a = alpha(full)
    tau = E = load = 0
    for u in range(n):
        for v in vertices(adj[u]):
            if v <= u:
                continue
            E += 1
            L, R = adj[u] ^ (1 << v), adj[v] ^ (1 << u)
            O = 0
            lr = {}
            for w in vertices(full & ~(adj[u] | adj[v])):
                left, right = adj[w] & L, adj[w] & R
                if left and right:
                    assert left.bit_count() == right.bit_count() == 1
                    lr[w] = (left.bit_length()-1, right.bit_length()-1)
                    O |= 1 << w
            assert alpha(O) <= a-1
            load += O.bit_count()
            for z in vertices(O):
                leaves = list(vertices(O & adj[z]))
                k = len(leaves)
                tau = max(tau, k)
                labels = [u, v]
                for w in [z, *leaves]:
                    l,r = lr[w]
                    labels.extend([l,w,r])
                assert len(set(labels)) == len(labels)
                model = template(k)
                for i,j in combinations(range(len(labels)), 2):
                    assert bool(adj[labels[i]] & (1 << labels[j])) == bool(model[i] & (1 << j))
                if k:
                    counts['induced_stars_extracted'] += 1
    assert load % 5 == 0
    if E and a >= 2:
        b = a-1
        delta = min(row.bit_count() for row in adj)
        if delta:
            assert load*b >= E*(delta-1)*(delta*(delta-1)-b)
        assert max(0,n-2*a)**3 <= a**3*(tau+2)*b*b
    counts['graphs'] += 1
    return {'order': n, 'independence': a, 'tau': tau, 'edge_load_total': load}


def main():
    exhaustive = Counter()
    for adj in small_graphs([],6):
        check(adj, exhaustive)
    examples = {}
    for name, adj in [('Petersen', generalized_petersen(5,2)),
                      ('dodecahedron', generalized_petersen(10,2)),
                      ('cyclic_three_branch_9', length_nine_example()),
                      *[(f'template_{k}', template(k)) for k in (1,2,4,8)]]:
        counts = Counter()
        examples[name] = {**check(adj, counts), **counts}
    print(json.dumps({'exhaustive': exhaustive, 'examples': examples}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
