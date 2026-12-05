"""Exact small-graph checks for the recursive pentagon-opposite classes."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    nbr = [0] * n
    for u, v in edges:
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    return nbr


def edges_of(nbr, vertices):
    for u in indices(vertices):
        for v in indices(nbr[u] & vertices & ~((1 << (u + 1)) - 1)):
            yield u, v


def girth_at_least_five(nbr):
    for u, v in combinations(range(len(nbr)), 2):
        common = nbr[u] & nbr[v]
        if common.bit_count() > 1 or (common and nbr[u] >> v & 1):
            return False
    return True


def union_neighbors(nbr, vertices):
    result = 0
    for v in indices(vertices):
        result |= nbr[v]
    return result


def opposites(nbr, vertices, u, v):
    left = nbr[u] & vertices & ~(1 << v)
    right = nbr[v] & vertices & ~(1 << u)
    return (union_neighbors(nbr, left) & union_neighbors(nbr, right)
            & vertices & ~((1 << u) | (1 << v)))


def rank_function(nbr):
    @lru_cache(None)
    def rank(vertices):
        largest_child = -1
        for u, v in edges_of(nbr, vertices):
            child = opposites(nbr, vertices, u, v)
            if child:
                assert child != vertices
                largest_child = max(largest_child, rank(child))
        return largest_child + 1
    return rank


def independence_function(nbr):
    @lru_cache(None)
    def alpha(vertices):
        if not vertices:
            return 0
        v = max(indices(vertices), key=lambda i: (nbr[i] & vertices).bit_count())
        rest = vertices & ~(1 << v)
        return max(alpha(rest), 1 + alpha(rest & ~nbr[v]))
    return alpha


def check_bound(n, a, rank):
    # Exact integer comparison with exponent 2 - 1 / (2 * 3^rank).
    denominator = 2 * 3**rank
    numerator = 2 * denominator - 1
    assert n**denominator <= 4**denominator * a**numerator


def explicit_pentagons(nbr, vertices):
    result = {edge: 0 for edge in edges_of(nbr, vertices)}
    for five in combinations(indices(vertices), 5):
        mask = sum(1 << v for v in five)
        if all((nbr[v] & mask).bit_count() == 2 for v in five):
            for u, v in edges_of(nbr, mask):
                opposite = mask & ~(nbr[u] | nbr[v] | (1 << u) | (1 << v))
                assert opposite.bit_count() == 1
                result[u, v] |= opposite
    return result


def check_small(nbr, totals):
    vertices = (1 << len(nbr)) - 1
    alpha = independence_function(nbr)
    rank = rank_function(nbr)
    a = alpha(vertices)
    level = rank(vertices)
    check_bound(len(nbr), a, level)
    assert level <= max(0, a - 1)
    brute = explicit_pentagons(nbr, vertices)
    for (u, v), child in brute.items():
        assert opposites(nbr, vertices, u, v) == child
        assert alpha(child) <= a - 1
        totals["opposite_sets_checked_by_five_vertex_subsets"] += 1
    if vertices:
        d = min(row.bit_count() for row in nbr)
        if d >= 2:
            load = max(x.bit_count() for x in brute.values())
            assert d * (d - 1)**2 <= (a - 1) * (load + d - 1)
            totals["minimum_degree_at_least_two_cases"] += 1
    for removed in range(len(nbr)):
        subset = vertices ^ (1 << removed)
        assert rank(subset) <= level
        for u, v in edges_of(nbr, subset):
            assert not opposites(nbr, subset, u, v) & ~brute[u, v]
        totals["single_vertex_deletions"] += 1
    totals["graphs"] += 1


def expand(nbr):
    n = len(nbr)
    u, v = 3 * n, 3 * n + 1
    all_edges = list(edges_of(nbr, (1 << n) - 1)) + [(u, v)]
    for x in range(n):
        left, right = n + x, 2 * n + x
        all_edges.extend([(u, left), (left, x), (x, right), (right, v)])
    return graph(3 * n + 2, all_edges)


def check_expansion(nbr):
    n = len(nbr)
    new = expand(nbr)
    old_vertices = (1 << n) - 1
    vertices = (1 << len(new)) - 1
    u, v = 3 * n, 3 * n + 1
    centers = (1 << u) | (1 << v)
    assert girth_at_least_five(new)
    assert opposites(new, vertices, u, v) == old_vertices
    for x, y in edges_of(nbr, old_vertices):
        assert opposites(new, vertices, x, y) == (opposites(nbr, old_vertices, x, y) | centers)
    for x in range(n):
        left, right = n + x, 2 * n + x
        neighbors = nbr[x]
        assert opposites(new, vertices, u, left) == (neighbors | (1 << right))
        assert opposites(new, vertices, v, right) == (neighbors | (1 << left))
        assert opposites(new, vertices, x, left) == ((neighbors << n) | (1 << v))
        assert opposites(new, vertices, x, right) == ((neighbors << (2 * n)) | (1 << u))
    return new


def generalized_petersen(n, step):
    rows = []
    for i in range(n):
        rows.extend([(i, (i + 1) % n), (i, n + i), (n + i, n + (i + step) % n)])
    return graph(2 * n, rows)


def main():
    totals = Counter()
    small_expansions = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for edge_mask in range(1 << len(pairs)):
            nbr = graph(n, (pairs[i] for i in indices(edge_mask)))
            if girth_at_least_five(nbr):
                check_small(nbr, totals)
                if 1 <= n <= 5:
                    new = check_expansion(nbr)
                    assert rank_function(new)((1 << len(new)) - 1) == 1 + rank_function(nbr)((1 << n) - 1)
                    small_expansions += 1
    for nbr in [generalized_petersen(5, 2), generalized_petersen(10, 2)]:
        assert girth_at_least_five(nbr)
        check_small(nbr, totals)
    tower = [{"rank": 0, "order": 1, "alpha": 1}]
    current = graph(1, [])
    for level in range(1, 7):
        a = 2 * len(current)
        current = check_expansion(current)
        full = (1 << len(current)) - 1
        assert len(current) == 2 * 3**level - 1
        assert rank_function(current)(full) == level
        if level <= 3:
            assert independence_function(current)(full) == a
        check_bound(len(current), a, level)
        tower.append({"rank": level, "order": len(current), "alpha_by_expansion_formula": a})
    print(json.dumps({"graph_checks": totals, "exhaustive_small_base_expansions": small_expansions,
                      "tower": tower}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
