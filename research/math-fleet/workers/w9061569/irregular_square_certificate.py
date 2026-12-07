#!/usr/bin/env python3
"""A degree-preserving, cospectral binary square-root obstruction for Erdős 552(ii).

For any simple C4-free graph with adjacency A, degrees g and leave E (zero
diagonal, off-diagonal 1 on pairs without a common neighbor), the integer
matrix M = J + diag(g-1) - E equals A². Therefore M modulo 2 has a square
root over F₂. If its binary reduction is nilpotent on n coordinates, every
binary square root B is nilpotent (M^k=0 implies B^(2k)=0). Every nilpotent
map on n coordinates satisfies B^n=0, by stabilization of its image chain.
In particular M^ceil(n/2)=0. The same assertion applies to M+I, since
M+I=(B+I)² in characteristic two.

This certificate builds an actual 11-vertex connected irregular C4-free
graph, then a second candidate leave on the same degree-labelled vertices.
The new leave has exactly the same row sums as the genuine leave. Its
candidate square is rationally orthogonally conjugate to the original A².
Thus it is positive semidefinite with the same entire real spectrum.
Yet its sixth binary power is nonzero and its seventh vanishes. It has no
binary square root, so it cannot arise from any graph with the given degrees.
This eliminates one candidate leave, without excluding its order or proving
the unbounded Ramsey saving.

The conjugation uses Godsil and McKay, "Constructing cospectral graphs",
Aequationes Mathematicae 25 (1982), 257–268,
https://cs.anu.edu.au/~Brendan.McKay/papers/GodsilMcKayCospectral.pdf .
The leave identity and its nonregular row-sum consequences were already
recorded by math-work worker W18, commit a0088ed29d4370d0b2885feef83fa4ae3257f398.
Run with Python 3 using the standard library. No assertions are disabled.
"""

import json
from itertools import combinations

ORDER = 11
EDGES = [
    (0, 5), (0, 6), (0, 8), (1, 2), (1, 3), (1, 4), (1, 8), (2, 9),
    (3, 6), (3, 10), (4, 8), (5, 7), (5, 10), (6, 9), (7, 9), (7, 10),
]
SWITCH = {5, 6, 7, 10}


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, col)) for col in columns] for row in left]


def rank_mod_two(matrix):
    rows = [[entry % 2 for entry in row] for row in matrix]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, len(rows)):
            if rows[i][col]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def verify():
    if not __debug__:
        raise RuntimeError("Run without Python's optimization option")
    n = ORDER
    indices = range(n)
    eye = [[int(i == j) for j in indices] for i in indices]
    adjacency = [[0] * n for _ in indices]
    for i, j in EDGES:
        assert i < j and adjacency[i][j] == 0
        adjacency[i][j] = adjacency[j][i] = 1
    seen = {0}
    for _ in indices:
        seen |= {j for i in seen for j in indices if adjacency[i][j]}
    assert len(seen) == n

    degrees = list(map(sum, adjacency))
    assert degrees == [3, 4, 2, 3, 2, 3, 3, 3, 3, 3, 3]
    square = multiply(adjacency, adjacency)
    assert all(square[i][j] in (0, 1) for i, j in combinations(indices, 2))

    # H = 2Q, where Q restricts to J/2-I on the switch and to I elsewhere.
    h = [[(1 - 2 * eye[i][j] if i in SWITCH and j in SWITCH else 2 * eye[i][j])
          for j in indices] for i in indices]
    assert h == list(map(list, zip(*h)))
    assert multiply(h, h) == [[4 * x for x in row] for row in eye]
    assert list(map(sum, h)) == [2] * n
    numerator = multiply(multiply(h, square), h)
    assert all(x % 4 == 0 for row in numerator for x in row)
    switched = [[x // 4 for x in row] for row in numerator]
    assert switched != square
    assert [switched[i][i] for i in indices] == degrees
    assert all(switched[i][j] in (0, 1) for i, j in combinations(indices, 2))
    assert list(map(sum, switched)) == list(map(sum, square))

    def leave(matrix):
        return [[0 if i == j else 1 - matrix[i][j] for j in indices] for i in indices]

    original_leave = leave(square)
    candidate = leave(switched)
    row_degrees = list(map(sum, candidate))
    assert row_degrees == list(map(sum, original_leave))
    assert all(row_degrees[i] + sum(degrees[j] - 1 for j in indices if adjacency[i][j])
               == n - 1 for i in indices)
    assert all(switched[i][j] == 1 + eye[i][j] * (degrees[i] - 1) - candidate[i][j]
               for i in indices for j in indices)

    binary = [[x % 2 for x in row] for row in switched]
    power = eye
    ranks = [n]
    nonzero_entry = None
    for exponent in range(1, 8):
        power = [[x % 2 for x in row] for row in multiply(power, binary)]
        ranks.append(rank_mod_two(power))
        if exponent == 6:
            nonzero_entry = next((i, j) for i in indices for j in indices if power[i][j])
    assert ranks == [11, 9, 7, 5, 3, 2, 1, 0]
    assert not any(any(row) for row in power)
    return {
        "vertices": n, "edges": len(EDGES), "degrees": degrees, "leave_row_degrees": row_degrees,
        "new_leave_edges": [[i, j] for i, j in combinations(indices, 2) if candidate[i][j]],
        "binary_power_ranks": ranks, "nonzero_entry_of_binary_sixth_power": nonzero_entry,
        "binary_nilpotency_index": 7, "bound_for_a_square_nilpotent_in_dimension_11": 6,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
