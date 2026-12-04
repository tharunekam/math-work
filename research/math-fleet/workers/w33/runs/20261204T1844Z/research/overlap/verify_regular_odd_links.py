#!/usr/bin/env python3
"""Exact finite checks distinguishing direction links from root-star links."""
from fractions import Fraction
from itertools import combinations
import json
import platform

BASE_MISSING = [3, 1, 2, 1, 0, 0, 2, 3, 3, 2, 0, 0, 1, 2, 1, 3]
BASE = [[-1 if BASE_MISSING[x] == i else 1 for i in range(4)] for x in range(16)]
assert all(sum(row) == 2 for row in BASE)
for x in range(16):
    for i in range(4):
        assert BASE[x][i] == BASE[x ^ (1 << i)][i]
    for i, j in combinations(range(4), 2):
        assert BASE[x][i] * BASE[x ^ (1 << i)][j] * BASE[x ^ (1 << j)][i] * BASE[x][j] == -1


def product_sign(x, direction):
    block, internal = divmod(direction, 4)
    p = sum((((x >> (4 * j)) & 15).bit_count() & 1) << j for j in range(4))
    return BASE[p][block] * BASE[(x >> (4 * block)) & 15][internal]


for x in range(1 << 16):
    assert sum(product_sign(x, i) for i in range(16)) == 4
root_signs = [product_sign(0, i) for i in range(16)]
positive = [i for i, s in enumerate(root_signs) if s == 1]
negative = [i for i, s in enumerate(root_signs) if s == -1]
cross = [[product_sign(1 << i, j) for j in negative] for i in positive]
assert (len(positive), len(negative)) == (10, 6)
assert all(product_sign(1 << i, j) == product_sign(1 << j, i)
           for i in positive for j in negative)
gram = [[sum(row[i] * row[j] for row in cross) for j in range(6)] for i in range(6)]
expected = [[(10 if i == j else -2) if i < 3 and j < 3
             else 10 if i >= 3 and j >= 3 else 4 for j in range(6)] for i in range(6)]
assert gram == expected
# This Gram matrix has eigenvalues 12,12,0,0,18+-12*sqrt(2):
# its constant-on-three-blocks restriction is [[6,12],[12,30]].
hall_ratios = []
for mask in range(1, 1 << len(negative)):
    selected_columns = [j for j in range(len(negative)) if mask >> j & 1]
    neighbors = [i for i in range(len(positive)) if any(cross[i][j] == 1 for j in selected_columns)]
    assert len(neighbors) >= len(selected_columns)
    hall_ratios.append(Fraction(len(neighbors), len(selected_columns)))
assert min(hall_ratios) == Fraction(3, 2)

# A separate 64-direction radius-two model. It is globally odd-signed
# by an explicit gauge, but it is NOT globally regular.
A = list(range(18))
J = list(range(18, 36))
B = list(range(36, 55))
C = list(range(55, 64))
U = [[0] * 64 for _ in range(64)]


def arc(a, b):
    assert not U[a][b] and not U[b][a]
    U[a][b], U[b][a] = 1, -1


for group, modulus in [(A, 19), (J, 19), (B, 19), (C, 9)]:
    for i, j in combinations(range(len(group)), 2):
        if (j - i) % modulus <= (modulus - 1) // 2:
            arc(group[i], group[j])
        else:
            arc(group[j], group[i])
for a in A:
    for b in B:
        arc(a, b)
for b in B:
    for j in J:
        arc(b, j)
for c in C:
    for b in B:
        arc(c, b)
for j in J:
    for c in C:
        arc(j, c)
for ai, a in enumerate(A):
    for ji, j in enumerate(J):
        if ai == 9 + ji:
            arc(a, j)
        else:
            arc(j, a)
for ai, a in enumerate(A):
    for ci, c in enumerate(C):
        if ci in {ai % 9, (ai + 1) % 9}:
            arc(c, a)
        else:
            arc(a, c)
s = [1] * 36 + [-1] * 28
assert all(U[i][j] == -U[j][i] and abs(U[i][j]) == 1
           for i, j in combinations(range(64), 2))
assert [sum(row) for row in U] == [7] * 36 + [-9] * 28


def gauge(x):
    bits = x.bit_count()
    if bits == 0 or bits >= 3:
        return 1
    i = (x & -x).bit_length() - 1
    if bits == 1:
        return s[i]
    y = x & (x - 1)
    j = (y & -y).bit_length() - 1
    return -U[i][j]


def sign64(x, i):
    canonical = -1 if (x & ((1 << i) - 1)).bit_count() & 1 else 1
    return canonical * gauge(x) * gauge(x ^ (1 << i))


assert [sign64(0, i) for i in range(64)] == s
assert sum(s) == 8
for i in range(64):
    assert sum(sign64(1 << i, j) for j in range(64)) == 8
for i, j in combinations(range(64), 2):
    assert sign64(0, i) * sign64(1 << i, j) * sign64(1 << j, i) * sign64(0, j) == -1
neighbors_B = [i for i in range(36) if any(U[i][j] == 1 for j in B)]
assert neighbors_B == A
alternative = J + B
assert len(alternative) == 37
for i, j in combinations(alternative, 2):
    assert not (sign64(1 << i, j) == 1 and sign64(1 << j, i) == 1)
bad_vertex = 3
bad_degree = sum(sign64(bad_vertex, i) == 1 for i in range(64))
assert bad_degree == 1

print(json.dumps({
    "command": "python w33-research/overlap/verify_regular_odd_links.py",
    "python": platform.python_version(), "exit_status": 0,
    "q16_actual_regular_odd_product": {
        "global_signed_degree": 4, "global_positive_degree": 10,
        "all_vertex_row_sums_checked": 1 << 16,
        "global_oddness_proof": "Four-block product of the exactly checked odd Q4 base; same-block faces inherit inner oddness, cross-block faces inherit outer oddness.",
        "root_positive_directions": positive, "root_negative_directions": negative,
        "star_crossing_matrix": cross, "gram": gram,
        "gram_largest_eigenvalue_exact": "18 + 12*sqrt(2)",
        "minimum_nonempty_star_Hall_ratio": str(min(hall_ratios)),
        "direction_expansion_ratio_would_be": "5/3",
        "conclusion": "The raw star matrix is not a sqrt(n)-norm compression, and the stronger directional expansion factor fails for stars. Weak Hall still holds in this example."
    },
    "q64_radius_two_obstruction": {
        "root_degree": 36, "every_root_neighbor_degree": 36,
        "root_faces_checked": 2016,
        "hall_failure_missing_subset": B, "its_retained_neighbors": neighbors_B,
        "current_star_size": 36, "legal_replacement_star_size": len(alternative),
        "legal_replacement_directions": alternative,
        "explicit_nonregular_vertex": bad_vertex, "degree_there": bad_degree,
        "scope": "Globally odd by gauge preservation, but not globally regular. This is a counterexample only to radius-two hypotheses, not the full regular-odd star question."
    },
    "scope": "Exact finite computations plus stated algebraic construction proofs, not Lean certificates. No unrestricted root theorem or global regular-odd star counterexample."
}, indent=2))
