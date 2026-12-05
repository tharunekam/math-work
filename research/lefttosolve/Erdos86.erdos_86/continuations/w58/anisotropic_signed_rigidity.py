"""Exact finite checks for anisotropic_signed_rigidity.md. Python standard library."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import json
from operator import xor


def audit(n):
    q = 1 << n
    edge_indices = {
        (i, x): h
        for h, (i, x) in enumerate(
            (i, x) for i in range(n) for x in range(q) if not x & (1 << i)
        )
    }
    edge_bit = [
        [1 << edge_indices[i, x & ~(1 << i)] for i in range(n)] for x in range(q)
    ]
    square_pairs = [
        (i, j, [
            (edge_bit[x][i], edge_bit[x ^ (1 << j)][i],
             edge_bit[x][j], edge_bit[x ^ (1 << i)][j])
            for x in range(q) if not x & ((1 << i) | (1 << j))
        ])
        for i, j in combinations(range(n), 2)
    ]
    masks = tuple(range(1 << n))
    vectors = tuple(product((-1, 0, 1), repeat=n))
    axis_mask = [
        sum(1 << pos for (i, _), pos in edge_indices.items() if s & (1 << i))
        for s in masks
    ]
    parity_graphs = [
        sum(1 << pos for (i, x), pos in edge_indices.items()
            if x.bit_count() % 2 == ((phase >> i) & 1))
        for phase in masks
    ]
    orders = (3, 4)
    tuple_parities = {
        r: Counter(reduce(xor, (1 << i for i in indices), 0)
                   for indices in product(range(n), repeat=r)) for r in orders
    }
    root_tests = [(1,) * q, tuple(int(x.bit_count() <= n // 2) for x in range(q))]
    records = {}
    for graph in range(1 << len(edge_indices)):
        if any(
            graph & (a | b | c | d) == (a | b | c | d)
            for _, _, squares in square_pairs for a, b, c, d in squares
        ):
            continue
        signs = [
            [1 if graph & edge_bit[x][i] else -1 for i in range(n)] for x in range(q)
        ]
        means = [sum(row[i] for row in signs) for i in range(n)]
        gram = [
            [sum(row[i] * row[j] for row in signs) for j in range(n)]
            for i in range(n)
        ]
        for i, j, squares in square_pairs:
            imbalance = 0
            for a, b, c, d in squares:
                taken = graph & (a | b | c | d)
                imbalance += int(taken == 0) - int(taken in (a | b, c | d))
            assert gram[i][j] == 4 * imbalance
        for weights in vectors:
            linear = [sum(v * a for v, a in zip(row, weights)) for row in signs]
            moment = sum(weights[i] * gram[i][j] * weights[j]
                         for i in range(n) for j in range(n))
            total = sum(w * m for w, m in zip(weights, means))
            assert sum((q * v - total) ** 2 for v in linear) == q * (q * moment - total**2)
        row_sums = [sum(row) for row in gram]
        total = sum(row_sums)
        alpha = Fraction(total, q * n**2)
        epsilon = Fraction(0)
        for s in masks:
            axes = [i for i in range(n) if s & (1 << i)]
            m = len(axes)
            within = sum(gram[i][j] for i in axes for j in axes)
            all_incident = sum(row_sums[i] for i in axes)
            outside = total - 2 * all_incident + within
            centered = n*n*within - 2*n*m*all_incident + m*m*total
            assert centered == n*(n-m)*within + n*m*outside - m*(n-m)*total
            epsilon = max(epsilon, Fraction(centered, q * n**4))
        squared_frobenius = sum(
            Fraction((n*n*gram[i][j] - total)**2, q*q*n**6)
            for i in range(n) for j in range(n)
        )
        doubly_centered = sum(
            Fraction((n*n*gram[i][j] - n*(row_sums[i]+row_sums[j]) + total)**2,
                     q*q*n**6)
            for i in range(n) for j in range(n)
        )
        assert doubly_centered <= 4 * epsilon
        remainder = max(Fraction(0), squared_frobenius - 4 * epsilon)
        assert remainder**2 <= 16 * alpha**2 * epsilon
        degree_signs = [sum(row) for row in signs]
        overlaps = [[sum(a*b for a, b in zip(rx, ry)) for ry in signs] for rx in signs]
        overlap_error = sum((n*overlaps[x][y] - degree_signs[x]*degree_signs[y])**2
                            for x in range(q) for y in range(q))
        assert Fraction(overlap_error, q*q*n**4) == doubly_centered
        neg_axes = [sum(1 << i for i, a in enumerate(row) if a == -1) for row in signs]
        for f in root_tests:
            moments = [sum(f[x] * (-1)**((s & neg_axes[x]).bit_count()) for x in range(q))
                       for s in masks]
            for r in orders:
                counts = tuple_parities[r]
                mean_numerator = sum(f[x] * degree_signs[x]**r for x in range(q))
                assert sum(c * moments[s] for s, c in counts.items()) == mean_numerator
                second_numerator = sum(c * moments[s]**2 for s, c in counts.items())
                assert second_numerator == sum(f[x]*f[y]*overlaps[x][y]**r
                                               for x in range(q) for y in range(q))
                variance = Fraction(second_numerator*n**r - mean_numerator**2, q*q*n**(2*r))
                assert 0 <= variance and variance**2 <= 4*r*r*epsilon
        records[graph] = means, gram

    for graph, (means, gram) in records.items():
        for s in masks:
            for phase in masks:
                replaced = graph & axis_mask[s] | parity_graphs[phase] & ~axis_mask[s]
                new_means, new_gram = records[replaced]
                assert new_means == [means[i] if s & (1 << i) else 0 for i in range(n)]
                assert all(new_gram[i][j] == (gram[i][j] if
                           i == j or (s & (1 << i) and s & (1 << j)) else 0)
                           for i in range(n) for j in range(n))
    return {
        "dimension": n, "all_graphs": 1 << len(edge_indices),
        "square_free_graphs": len(records),
        "geometric_pair_statistics": len(records) * len(square_pairs),
        "ternary_weight_variance_tests": len(records) * len(vectors),
        "centered_subset_identities": len(records) * len(masks),
        "mask_and_phase_transforms": len(records) * len(masks)**2,
        "graphs_passing_both_frobenius_bounds": len(records),
        "weighted_higher_moment_bounds": len(records) * len(root_tests) * len(orders),
    }


if __name__ == "__main__":
    print(json.dumps({"arithmetic": "exact integer and rational", "dimensions": [
        audit(2), audit(3)
    ]}, indent=2))
