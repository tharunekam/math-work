"""Compare the exact integral with exhaustive label retention and uniform local minima."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json

from pentagon_depth_check import edges_of, graph, indices, independence_function, generalized_petersen
from c4_only_pentagon_check import c4_free, opposite, polarity


def subsets(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            return
        current = (current - 1) & mask


def survival_integral(rates):
    coefficients = [F(1)]
    for rate in rates:
        extended = coefficients + [F(0)]
        for i, weight in enumerate(coefficients):
            extended[i + 1] -= rate * weight
        coefficients = extended
    return sum(weight / (i + 1) for i, weight in enumerate(coefficients))


def check_pivot(adjacency, universe, u, v, U, alpha, p, q, counts):
    L = adjacency[u] & ~adjacency[v] & ~(1 << v)
    R = adjacency[v] & ~adjacency[u] & ~(1 << u)
    assert L & R == 0
    left_edges = len(list(edges_of(adjacency, L)))
    right_edges = len(list(edges_of(adjacency, R)))
    assert all((adjacency[x] & (L | R)).bit_count() <= 1 for x in indices(L | R))
    labels = {x: (adjacency[x] & L, adjacency[x] & R) for x in indices(U)}
    assert all(l.bit_count() == r.bit_count() == 1 for l, r in labels.values())
    formula = ((1-p) * L.bit_count() - (1-p)**2 * left_edges
               + (1-q) * R.bit_count() - (1-q)**2 * right_edges)
    for x, (left, right) in labels.items():
        neighbors = list(indices(adjacency[x] & U))
        same_left = sum(labels[y][0] == left for y in neighbors)
        same_right = sum(labels[y][1] == right for y in neighbors)
        assert len({labels[y][0] for y in neighbors}) == len(neighbors)
        assert len({labels[y][1] for y in neighbors}) == len(neighbors)
        assert all(labels[y] != (left, right) for y in neighbors)
        counts[f"vertex_with_{same_left+same_right}_shared_labels"] += 1
        rates = [q] * same_left + [p] * same_right + [p*q] * (len(neighbors)-same_left-same_right)
        formula += p * q * survival_integral(rates)
    brute = F(0)
    for A in subsets(L):
        weight_left = p**A.bit_count() * (1-p)**(L ^ A).bit_count()
        for B in subsets(R):
            weight = weight_left * q**B.bit_count() * (1-q)**(R ^ B).bit_count()
            sel = sum(1 << x for x, (l, r) in labels.items() if l & A and r & B)
            unused = (L ^ A) | (R ^ B)
            assert all(adjacency[x] & unused == 0 for x in indices(sel))
            value = alpha(unused) + sum(F(1, 1+(adjacency[x] & sel).bit_count()) for x in indices(sel))
            brute += weight * value
            counts["retention_outcomes"] += 1
    assert formula == brute <= alpha(universe)
    counts["exact_expectations"] += 1


def examine(adjacency, counts):
    assert c4_free(adjacency)
    universe = (1 << len(adjacency))-1
    alpha = independence_function(adjacency)
    for u, v in edges_of(adjacency, universe):
        U = opposite(adjacency, universe, u, v)
        if not U:
            continue
        # Check the whole opposite set plus all one-vertex deletions.
        for S in sorted({U} | {U ^ (1 << x) for x in indices(U)}):
            for p, q in [(F(1,3), F(2,3)), (F(1,2), F(1,2))]:
                check_pivot(adjacency, universe, u, v, S, alpha, p, q, counts)
    counts["graphs"] += 1


def main():
    counts = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adjacency = graph(n, (pair for i, pair in enumerate(pairs) if (mask >> i) & 1))
            if c4_free(adjacency):
                examine(adjacency, counts)
    # One opposite has both kinds of exceptional neighbors.
    fixture = graph(9, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(4,6),
                        (2,7),(5,7),(3,8),(4,8),(6,7),(6,8)])
    for adjacency in [fixture, generalized_petersen(5,2), generalized_petersen(10,2), polarity(3)]:
        examine(adjacency, counts)
    assert counts["vertex_with_2_shared_labels"] > 0
    print(json.dumps(dict(sorted(counts.items())), indent=2))


if __name__ == "__main__":
    main()
