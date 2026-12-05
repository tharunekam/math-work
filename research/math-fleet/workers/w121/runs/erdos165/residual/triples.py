"""Audit triple-codegree fluctuation and edge drift identities by integer arithmetic."""
import json
from collections import Counter
from itertools import combinations
from enumerate import triangle_free_graphs


def members(bits):
    while bits:
        bit = bits & -bits
        bits ^= bit
        yield bit.bit_length() - 1


def check(rows, counts):
    n = len(rows)
    full = (1 << n) - 1
    degree = [row.bit_count() for row in rows]
    h = sum(degree)
    degree_sq = sum(d * d for d in degree)
    next_edges = 0
    for v, neighbors in enumerate(rows):
        outside = full & ~(neighbors | 1 << v)
        edges = sum((rows[w] & outside).bit_count() for w in members(outside))
        assert h - 2 * sum(degree[w] for w in members(neighbors)) == edges
        next_edges += edges
    assert next_edges == n * h - 2 * degree_sq
    nonedges = [(u, v) for u, v in combinations(range(n), 2) if not (rows[u] >> v & 1)]
    co = [(rows[u] & rows[v]).bit_count() for u, v in nonedges]
    regular = n > 0 and len(set(degree)) == 1 and len(set(co)) == 1
    for pair, (u, v) in enumerate(nonedges):
        common = rows[u] & rows[v]
        residual = full & ~(rows[u] | rows[v] | (1 << u) | (1 << v))
        shared = [(rows[w] & common).bit_count() for w in members(residual)]
        first = sum(shared)
        second = sum(c * c for c in shared)
        assert first == sum(degree[x] - 2 for x in members(common))
        twice_pairs = second - first
        assert twice_pairs == 2 * sum((rows[x] & rows[y]).bit_count() - 2
                                      for x, y in combinations(members(common), 2))
        assert len(shared) * second - first * first >= first * (len(shared) - first)
        counts['nonedge_pairs'] += 1
        if regular:
            d, mu = degree[0], co[pair]
            assert first == mu * (d - 2)
            assert twice_pairs == mu * (mu - 1) * (mu - 2)
            assert len(shared) == n - 2 - 2 * d + mu
            for w, triple in zip(members(residual), shared):
                new = residual & ~(rows[w] | (1 << w))
                assert new.bit_count() == n - 3 - 3 * d + 3 * mu - triple
    counts['graphs'] += 1


if __name__ == '__main__':
    reports = {}
    for n in range(8):
        counts = Counter()
        for rows in triangle_free_graphs(n):
            check(rows, counts)
        reports[n] = dict(counts)
    # Petersen has fractional triple mean and Clebsch has integral triple mean.
    pairs = list(combinations(range(5), 2))
    petersen = [sum(1 << j for j, v in enumerate(pairs) if set(u).isdisjoint(v)) for u in pairs]
    clebsch = [sum(1 << (u ^ delta) for delta in (1, 2, 4, 8, 15)) for u in range(16)]
    for name, graph in [('Petersen', petersen), ('Clebsch', clebsch)]:
        counts = Counter()
        check(graph, counts)
        n, d = len(graph), graph[0].bit_count()
        u, v = next((u, v) for u, v in combinations(range(n), 2) if not (graph[u] >> v & 1))
        common = graph[u] & graph[v]
        outside = ((1 << n) - 1) & ~(graph[u] | graph[v] | (1 << u) | (1 << v))
        histogram = Counter((common & graph[w]).bit_count() for w in members(outside))
        reports[name] = dict(order=n, degree=d, codegree=common.bit_count(), histogram=histogram)
    print(json.dumps(reports, indent=2))
