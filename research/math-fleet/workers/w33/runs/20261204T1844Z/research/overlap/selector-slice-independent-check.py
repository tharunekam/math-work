#!/usr/bin/env python3
"""Independent signed-edge and common-neighbor verification of the selector family."""
from fractions import Fraction
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json
import platform


def check(n):
    d = n - 1
    size = 1 << n
    base_mask = (1 << d) - 1

    def sign(vertex, direction):
        base = vertex & base_mask
        if direction == d:
            exponent = base.bit_count()
        elif vertex >> d == 0:
            exponent = (base & ~(1 << direction)).bit_count()
        else:
            exponent = (base & ((1 << direction) - 1)).bit_count()
        return (-1) ** (exponent % 2)

    rows = [[sign(x, i) for i in range(n)] for x in range(size)]
    neighbors = [0] * size
    positive_incidence = 0
    for x in range(size):
        for i in range(n):
            y = x ^ (1 << i)
            assert rows[x][i] == rows[y][i]
            if rows[x][i] == 1:
                positive_incidence += 1
                neighbors[x] |= 1 << y
    assert positive_incidence % 2 == 0
    edges = positive_incidence // 2
    bad_pairs = [(x, y) for x in range(size) for y in range(x + 1, size)
                 if (neighbors[x] & neighbors[y]).bit_count() >= 2]
    assert not bad_pairs
    q = {}
    for i, j in combinations(range(n), 2):
        negative = 0
        for x in range(size):
            signs = [rows[x][i], rows[x ^ (1 << i)][j],
                     rows[x ^ (1 << j)][i], rows[x][j]]
            product = signs[0] * signs[1] * signs[2] * signs[3]
            assert not all(s == 1 for s in signs)
            negative += product == -1
        # Four roots represent each actual square, so this ratio is unchanged.
        q[i, j] = Fraction(negative, size)
        assert q[i, j] == (Fraction(1) if (i, j) == (d - 1, d) else Fraction(1, 2))
    for selector in (0, 1):
        for i, j in combinations(range(d), 2):
            for base in range(1 << d):
                x = base | (selector << d)
                product = rows[x][i] * rows[x ^ (1 << i)][j] * rows[x ^ (1 << j)][i] * rows[x][j]
                assert product == (1 if selector == 0 else -1)
    theta = sum(min(a, 1 - a) for a in q.values()) / len(q)
    chi = sum(a * (1 - a) for a in q.values()) / len(q)
    assert edges == (2 * n + 1) * (1 << (n - 3))
    density = Fraction(edges, n * (1 << (n - 1)))
    assert density == Fraction(1, 2) + Fraction(1, 4 * n)
    assert theta == Fraction(1, 2) - Fraction(1, n * (n - 1))
    assert chi == Fraction(1, 4) - Fraction(1, 2 * n * (n - 1))
    return {"n": n, "edges": edges, "density": str(density),
            "theta": str(theta), "chi": str(chi),
            "exceptional_pair": [d - 1, d], "exceptional_q": "1",
            "all_other_pair_q": "1/2", "conditional_chi_in_both_slices": "0",
            "piece_label_entropy_bits": 1,
            "common_neighbor_pairs_checked": size * (size - 1) // 2,
            "four_cycle_pairs": 0,
            "canonical_odd_graph_edge_advantage": 1 << (n - 3)}


print(json.dumps({
    "command": "python w33-research/overlap/selector-slice-independent-check.py",
    "python": platform.python_version(), "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "exit_status": 0, "results": [check(n) for n in range(3, 11)],
    "scope": "Independent finite verification and common-neighbor C4 check. The family is not globally edge-optimal; no local normalization or unrestricted root conclusion is claimed."
}, indent=2))
