#!/usr/bin/env python3
"""Exhaustive finite audit of the near-maximum exchange graph lemmas.

This is auxiliary validation, not a Ramsey-number proof or Lean verdict.
Every simple labelled triangle-free graph of order 1 through 6 is tested.
Two implementations of allowed matching edges are compared: enumeration of
all injections and an independent fixed-edge augmenting-path test.
"""
import itertools
import json
from collections import Counter


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def independent_sets(adj):
    n = len(adj)
    independent = [True] * (1 << n)
    for m in range(1, 1 << n):
        b = m & -m
        v = b.bit_length() - 1
        independent[m] = independent[m ^ b] and not (adj[v] & (m ^ b))
    return [m for m, yes in enumerate(independent) if yes]


def matching_edges_enumeration(adj, X, Y):
    xs = list(bits(X))
    out = set()
    found = False

    def visit(k, unused, path):
        nonlocal found
        if k == len(xs):
            found = True
            out.update(path)
            return
        x = xs[k]
        for u in bits(adj[x] & unused):
            visit(k + 1, unused ^ (1 << u), path + [(u, x)])

    visit(0, Y, [])
    assert found
    return out


def matching_possible(adj, X, Y):
    # Standard augmenting paths; no enumeration of completed injections.
    partner = {}

    def augment(x, seen):
        for u in bits(adj[x] & Y):
            if u in seen:
                continue
            seen.add(u)
            if u not in partner or augment(partner[u], seen):
                partner[u] = x
                return True
        return False

    return all(augment(x, set()) for x in bits(X))


def matching_edges_fixed(adj, X, Y):
    assert matching_possible(adj, X, Y)
    return {(u, x) for x in bits(X) for u in bits(adj[x] & Y)
            if matching_possible(adj, X ^ (1 << x), Y ^ (1 << u))}


def components(n, E):
    adj = [0] * n
    for u, x in E:
        adj[u] |= 1 << x
        adj[x] |= 1 << u
    remaining = (1 << n) - 1
    result = []
    while remaining:
        frontier = remaining & -remaining
        C = 0
        while frontier:
            C |= frontier
            neighbours = 0
            for v in bits(frontier):
                neighbours |= adj[v]
            frontier = neighbours & ~C
        remaining &= ~C
        result.append(C)
    return result


def graph_stream(n):
    pairs = list(itertools.combinations(range(n), 2))
    triangles = [(1 << pairs.index((i, j))) | (1 << pairs.index((i, k))) |
                 (1 << pairs.index((j, k))) for i, j, k in itertools.combinations(range(n), 3)]
    for mask in range(1 << len(pairs)):
        if any(mask & tri == tri for tri in triangles):
            continue
        adj = [0] * n
        for i in bits(mask):
            u, v = pairs[i]
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        yield adj


def audit(max_n=6):
    counts = Counter()
    by_order = {}
    for n in range(1, max_n + 1):
        full = (1 << n) - 1
        local = Counter()
        for adj in graph_stream(n):
            local['graphs'] += 1
            ind = independent_sets(adj)
            alpha = max(m.bit_count() for m in ind)
            # Independence numbers of ALL vertex deletions, computed separately
            # from any matching relation.
            residual = [max(m.bit_count() for m in ind if not m & D) for D in range(1 << n)]
            drop = [min(D.bit_count() for D, b in enumerate(residual) if b < alpha - r)
                    for r in range(alpha)]
            for S in ind:
                if S.bit_count() != alpha:
                    continue
                local['maximum_sets'] += 1
                by_slack = [set() for _ in range(alpha)]
                for I in ind:
                    if not I:
                        continue
                    X, Y = I & ~S, S & ~I
                    first = matching_edges_enumeration(adj, X, Y)
                    second = matching_edges_fixed(adj, X, Y)
                    assert first == second
                    local['independent_set_matching_comparisons'] += 1
                    by_slack[alpha - I.bit_count()].update(first)
                E = set()
                for r in range(alpha):
                    local['exchange_graphs'] += 1
                    E |= by_slack[r]
                    C = components(n, E)
                    for I in ind:
                        if I.bit_count() < alpha - r:
                            continue
                        deficits = [(S & A).bit_count() - (I & A).bit_count() for A in C]
                        assert all(d >= 0 for d in deficits)
                        assert sum(deficits) == alpha - I.bit_count()
                        local['component_capacity_checks'] += len(C)
                    # Every union of components with more than r S vertices
                    # excludes every independent set of order >= alpha-r.
                    for union in range(1 << len(C)):
                        D = 0
                        for i in bits(union):
                            D |= C[i]
                        if (D & S).bit_count() > r:
                            assert residual[D] < alpha - r
                            assert D.bit_count() >= drop[r]
                            local['component_union_deletion_checks'] += 1
                    # Active-neighbour lower bound in terms of the exact
                    # minimum deletion size delta_r.
                    T = S
                    while T:
                        t = T.bit_count()
                        if t > r:
                            N = 0
                            for u, x in E:
                                if T & (1 << u):
                                    N |= 1 << x
                            assert max(t, N.bit_count() + r + 1) >= drop[r]
                            local['active_neighbour_checks'] += 1
                        T = (T - 1) & S
                    t = r + 1
                    for s in range(1, alpha + 1):
                        small_mass = sum((S & A).bit_count() for A in C
                                         if 0 < (S & A).bit_count() <= s)
                        assert small_mass <= (n // drop[r]) * (t + s - 1) + t - 1
                        local['packing_bound_checks'] += 1
        counts.update(local)
        by_order[str(n)] = dict(local)
    return {'scope': 'all labelled triangle-free simple graphs, orders 1 to ' + str(max_n),
            'matching_edge_crosscheck': 'all completed injections vs fixed-edge augmenting paths',
            'status': 'all assertions passed', 'totals': dict(counts), 'by_order': by_order,
            'not_an_official_lean_checker': True}


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2, sort_keys=True))
