"""Exact C4-free checks, including triangles, of the pentagon-opposite recurrence."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
import json

from pentagon_depth_check import (
    edges_of, expand, explicit_pentagons, graph, independence_function, indices, union_neighbors,
)


def c4_free(nbr):
    return all((nbr[u] & nbr[v]).bit_count() <= 1
               for u, v in combinations(range(len(nbr)), 2))


def opposite(nbr, vertices, u, v):
    closed = nbr[u] | nbr[v]
    left = vertices & nbr[u] & ~nbr[v] & ~(1 << v)
    right = vertices & nbr[v] & ~nbr[u] & ~(1 << u)
    return vertices & ~closed & union_neighbors(nbr, left) & union_neighbors(nbr, right)


def rank_function(nbr):
    @lru_cache(None)
    def rank(vertices):
        largest = -1
        for u, v in edges_of(nbr, vertices):
            child = opposite(nbr, vertices, u, v)
            if child:
                assert child != vertices
                largest = max(largest, rank(child))
        return largest + 1
    return rank


def check_order(n, a, depth):
    denominator = 2 * 3**depth
    assert n**denominator <= 6**denominator * a**(2 * denominator - 1)
    if depth == 0 and n > 2 * a:
        assert (n - 2 * a)**2 <= a*a * (2*a - 1)


def examine(nbr, totals):
    n = len(nbr)
    vertices = (1 << n) - 1
    assert c4_free(nbr)
    alpha = independence_function(nbr)
    a = alpha(vertices)
    rank = rank_function(nbr)
    depth = rank(vertices)
    check_order(n, a, depth)
    assert depth <= max(a - 1, 0)
    brute = explicit_pentagons(nbr, vertices)
    has_triangle = any(nbr[u] & nbr[v] for u, v in brute)
    totals["graphs"] += 1
    totals["graphs_with_triangles"] += int(has_triangle)
    totals["graphs_with_triangles_and_pentagons"] += int(has_triangle and depth > 0)
    totals["pentagon_free_graphs"] += int(depth == 0)
    largest = max((mask.bit_count() for mask in brute.values()), default=0)
    for (u, v), child in brute.items():
        assert opposite(nbr, vertices, u, v) == child
        assert alpha(child) <= a - 1
        totals["opposite_sets_compared"] += 1
    d = min((row.bit_count() for row in nbr), default=0)
    if d >= 2:
        assert d * (d - 2)**2 <= (a - 1) * (2 * (d - 2) + largest)
        totals["minimum_degree_at_least_two"] += 1
    if depth == 0 and d >= 2:
        assert (d - 1)**2 <= 2 * a - 1
    for v in range(n):
        t = nbr[v].bit_count()
        sphere = 0
        within = 0
        for u in indices(nbr[v]):
            branch = nbr[u] & ~nbr[v] & ~(1 << v)
            assert not sphere & branch
            assert branch.bit_count() >= max(0, nbr[u].bit_count() - 2)
            for x in indices(branch):
                assert (nbr[x] & branch).bit_count() <= 1
            within += sum(1 for _ in edges_of(nbr, branch))
            sphere |= branch
        m = sphere.bit_count()
        assert m >= t * max(0, d - 2)
        assert alpha(sphere) <= a - 1
        all_edges = sum(1 for _ in edges_of(nbr, sphere))
        load = sum(brute[tuple(sorted((u, v)))].bit_count() for u in indices(nbr[v]))
        assert 2 * (all_edges - within) == load
        assert 2 * within <= m
        assert m * m <= (a - 1) * (2 * m + load)
        if d >= 2:
            assert (t * (d - 2))**2 <= (a - 1) * (2 * t * (d - 2) + load)
        totals["root_decompositions"] += 1
        subset = vertices ^ (1 << v)
        assert rank(subset) <= depth
        for x, y in edges_of(nbr, subset):
            assert not opposite(nbr, subset, x, y) & ~brute[x, y]
    return {"n": n, "alpha": a, "rank": depth, "min_degree": d,
            "max_opposites": largest, "has_triangle": has_triangle}


def polarity(prime):
    points = [(1, x, y) for x in range(prime) for y in range(prime)]
    points += [(0, 1, x) for x in range(prime)] + [(0, 0, 1)]
    pairs = [(u, v) for u, v in combinations(range(len(points)), 2)
             if sum(x * y for x, y in zip(points[u], points[v])) % prime == 0]
    return graph(len(points), pairs)


def main():
    exhaustive = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            nbr = graph(n, (pairs[i] for i in indices(mask)))
            if c4_free(nbr):
                examine(nbr, exhaustive)
    targeted = Counter()
    polarities = {str(p): examine(polarity(p), targeted) for p in [2, 3, 5]}
    current = graph(3, [(0, 1), (1, 2), (0, 2)])
    triangle_tower = []
    for stage in range(6):
        full = (1 << len(current)) - 1
        assert c4_free(current) and current[0] & current[1]
        depth = rank_function(current)(full)
        assert depth == stage
        a = 1 if stage == 0 else 2 * ((len(current) - 2) // 3)
        check_order(len(current), a, depth)
        triangle_tower.append({"n": len(current), "rank": depth, "alpha_by_construction": a})
        if stage < 5:
            current = expand(current)
    print(json.dumps({"exhaustive_through_six": exhaustive, "polarity_totals": targeted,
                      "polarity_examples": polarities, "triangle_tower": triangle_tower},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
