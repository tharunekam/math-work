"""Exact checks for the 16-by-32 tensor obstruction. Run with Python 3 and SymPy."""
import json
from itertools import combinations
from sympy import Matrix, eye, kronecker_product


def rank_mod(matrix, p):
    rows = [[int(matrix[i, j]) % p for j in range(matrix.cols)] for i in range(matrix.rows)]
    rank = 0
    for c in range(matrix.cols):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        v = [(x * pow(rows[rank][c], -1, p)) % p for x in rows[rank]]
        for i in range(rank + 1, len(rows)):
            rows[i] = [(x - rows[i][c] * y) % p for x, y in zip(rows[i], v)]
        rank += 1
    return rank


def certify():
    p = Matrix([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])
    q = Matrix([[1, -1, -1, 0], [1, 1, 0, 1], [1, 0, 1, -1], [0, -1, 1, 1]])
    assert p * p.T == 4 * eye(4) and q * q.T == 3 * eye(4)
    u = kronecker_product(p, eye(4))
    v = kronecker_product(eye(4), q)
    a = u.row_join(v)
    c = v.col_join(-u)
    assert (a * c).is_zero_matrix
    assert a.rank() == c.rank() == 16
    assert rank_mod(u, 2) == 4 and rank_mod(v, 3) == 8
    assert (rank_mod(a, 2), rank_mod(a, 3)) == (16, 16)
    counts = {}
    for k in range(c.cols):
        s = [j for j in range(a.cols) if c[j, k]]
        sub = a[:, s]
        assert sub.rank() == len(s) - 1
        for j in range(len(s)):
            assert sub[:, [i for i in range(len(s)) if i != j]].rank() == len(s) - 1
        for i in range(a.rows):
            terms = sorted([a[i, j] * c[j, k] for j in s if a[i, j]])
            assert terms in ([], [-1, 1])
        counts[len(s)] = counts.get(len(s), 0) + 1
    return {"P": p.tolist(), "Q": q.tolist(), "determinants": [p.det(), q.det()],
            "block_determinant_magnitudes": [abs(u.det()), abs(v.det())],
            "red_binary_rank": rank_mod(u, 2), "blue_ternary_rank": rank_mod(v, 3),
            "ambient_rank": 16, "generating_circuit_sizes": counts,
            "signed_circuit_and_partial_sum_checks": "pass"}


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2, default=int))
