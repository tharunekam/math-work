#!/usr/bin/env python3
"""Exact checks of the pentagon and three-branch inequalities. Standard library only."""

from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import comb


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def small_graphs(adj, limit):
    """Add the largest labelled vertex. Two of its new neighbours cannot
    be adjacent or share an old neighbour, exactly the new C3/C4 exclusions."""
    yield adj
    n = len(adj)
    if n == limit:
        return
    for mask in range(1 << n):
        if any(adj[u] & (1 << v) or adj[u] & adj[v]
               for u, v in combinations(vertices(mask), 2)):
            continue
        next_adj = [a | ((1 << n) if mask & (1 << u) else 0)
                    for u, a in enumerate(adj)]
        yield from small_graphs(next_adj + [mask], limit)


def make_graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def generalized_petersen(n, step):
    edges = [(i, (i + 1) % n) for i in range(n)]
    edges += [(i, i+n) for i in range(n)]
    edges += [(i+n, (i+step) % n+n) for i in range(n)]
    return make_graph(2*n, edges)


def length_nine_example():
    edges = [(0, i) for i in range(1, 4)]
    edges += [(4+i, 4+((i+1) % 9)) for i in range(9)]
    edges += [(1+i % 3, 4+i) for i in range(9)]
    return make_graph(13, edges)


def check(adj, counts):
    n = len(adj)
    full = (1 << n) - 1
    deg = [s.bit_count() for s in adj]
    assert all((adj[u] & adj[v]).bit_count() <= 1 and
               (not (adj[u] & (1 << v)) or not (adj[u] & adj[v]))
               for u, v in combinations(range(n), 2))

    @cache
    def alpha(mask):
        if not mask:
            return 0
        v = max(vertices(mask), key=lambda i: (adj[i] & mask).bit_count())
        rest = mask ^ (1 << v)
        return max(alpha(rest), 1 + alpha(rest & ~adj[v]))

    def edges(mask):
        return sum((adj[u] & mask).bit_count() for u in vertices(mask)) // 2

    a = alpha(full)
    total_pentagons = 0
    for v in range(n):
        d, q = deg[v], a-deg[v]
        branches = [adj[u] & ~(1 << v) for u in vertices(adj[v])]
        b = [s.bit_count() for s in branches]
        M = sum(b)
        assert q >= 0 and all(s <= q+1 for s in b)
        counts['roots'] += 1
        c5_twice = 0
        for u in vertices(adj[v]):
            for x in vertices(adj[u] & ~(1 << v)):
                for y in vertices(adj[x] & ~(1 << u | 1 << v)):
                    c5_twice += (adj[y] & adj[v] & ~(1 << u | 1 << x)).bit_count()
        assert c5_twice % 2 == 0
        c5 = c5_twice // 2
        total_pentagons += c5
        assert c5 == edges(sum(branches))
        for t in range(2, d+1):
            K = min(q+t, a-1)
            assert K >= 1
            size_sum = size_sq_sum = edge_sum = 0
            for indices in combinations(range(d), t):
                Y = sum(branches[i] for i in indices)
                y, e, ind = Y.bit_count(), edges(Y), alpha(Y)
                assert ind <= K
                assert 2 * e * K >= y*y-y*K
                if t == 2:
                    assert ind == y-e
                if t == 3:
                    assert 9*ind >= 4*y and e >= 9*(y-2*ind)
                    pending = Y
                    while pending:
                        component = todo = pending & -pending
                        while todo:
                            bit = todo & -todo
                            todo ^= bit
                            nxt = adj[bit.bit_length()-1] & Y & ~component
                            component |= nxt
                            todo |= nxt
                        pending &= ~component
                        if all((adj[w] & Y).bit_count() == 2
                               for w in vertices(component)):
                            length = component.bit_count()
                            assert length >= 6 and length % 3 == 0
                            counts['three_branch_cycle_length_' + str(length)] += 1
                size_sum += y
                size_sq_sum += y*y
                edge_sum += e
                counts['branch_subsets'] += 1
            N = comb(d,t)
            variance = d * sum(x*x for x in b) - M*M
            assert d*size_sum == N*t*M
            assert d*d*(d-1)*size_sq_sum == N*(t*t*M*M*(d-1) + t*(d-t)*variance)
            assert d*(d-1)*edge_sum == N*t*(t-1)*c5
            assert 2*c5*t*(t-1)*K*N >= d*(d-1)*(size_sq_sum-K*size_sum)
            counts['averaged_bounds'] += 1
        if d >= 3:
            assert 4*M <= 3*d*min(q+3,a-1)
    assert total_pentagons % 5 == 0
    saturated = 0
    for u in range(n):
        for v in vertices(adj[u]):
            if u >= v:
                continue
            allowed = full & ~(adj[u] | adj[v])
            if alpha(allowed) != a-1:
                continue
            counts['critical_edges'] += 1
            saturated += int(deg[u]+deg[v] == a+2)
            left = adj[u] ^ (1 << v)
            right = adj[v] ^ (1 << u)
            for ws in combinations(vertices(allowed), a-1):
                W = sum(1 << w for w in ws)
                if edges(W):
                    continue
                doubles = sum(bool(adj[w] & left) and bool(adj[w] & right)
                              for w in ws)
                assert doubles >= deg[u]+deg[v]-a-1
                counts['critical_witnesses'] += 1
    assert saturated <= total_pentagons
    counts['saturated_critical_edges'] += saturated
    correction = sum(x*max(a-x-5, 0) for x in deg if 1 <= x <= 2)
    assert 7*sum(x*x for x in deg) <= (3*a+13)*sum(deg)+correction
    counts['graphs'] += 1
    return {'order': n, 'independence': a, 'pentagons': total_pentagons//5}


def main():
    counts = Counter()
    orders = Counter()
    for adj in small_graphs([], 6):
        check(adj, counts)
        orders[len(adj)] += 1
    families = {}
    for name, adj in [('Petersen', generalized_petersen(5, 2)),
                      ('dodecahedron', generalized_petersen(10, 2)),
                      ('cyclic_three_branch_9', length_nine_example())]:
        stats = Counter()
        families[name] = {**check(adj, stats), **stats}
    print(json.dumps({'exhaustive_labelled_orders': orders, 'exhaustive': counts,
                      'examples': families}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
