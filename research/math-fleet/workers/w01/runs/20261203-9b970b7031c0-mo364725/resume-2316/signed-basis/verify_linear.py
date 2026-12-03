"""Exact finite-plane factors for the linear-support tensor obstruction."""
from itertools import product, combinations
from math import gcd
import json
from sympy import Matrix
from verify_tensor import rank_mod


def eighth_product(x, y):
    z = 0
    for j in range(3):
        if (y >> j) & 1:
            z ^= x << j
    for bit in (4, 3):
        if z & (1 << bit):
            z ^= 11 << (bit - 3)
    return z


def plane(q):
    points = [(1, u, v) for u, v in product(range(q), repeat=2)]
    points += [(0, 1, u) for u in range(q)] + [(0, 0, 1)]
    def incident(x, l):
        if q == 8:
            a, b, c = (eighth_product(u, v) for u, v in zip(x, l))
            return (a ^ b ^ c) == 0
        return sum(u * v for u, v in zip(x, l)) % q == 0
    return Matrix([[int(incident(x, l)) for l in points] for x in points])


def maximum_overlap(m):
    cols = [set(i for i in range(m.rows) if m[i, j]) for j in range(m.cols)]
    return max(len(x & y) for x, y in combinations(cols, 2))


def certify():
    p = plane(8)[1:, 1:]
    whole_q = plane(3)
    assert whole_q[0, 0] == 0
    q = whole_q[1:, 1:]
    dp, dq = map(lambda m: int(m.det(method="domain-ge")), (p, q))
    assert gcd(dp, dq) == 1
    assert maximum_overlap(p) == maximum_overlap(q) == 1
    assert maximum_overlap(p.T) == maximum_overlap(q.T) == 1
    a, b = p.rows, q.rows
    red, blue = rank_mod(p, 2)*b, rank_mod(q, 3)*a
    assert red + blue < a*b
    return {"factor_orders": [a,b], "factor_determinants": [dp, dq],
            "binary_rank_P": rank_mod(p,2), "ternary_rank_Q": rank_mod(q,3),
            "tensor_rows": a*b, "tensor_columns": 2*a*b,
            "binary_red_rank": red,"ternary_blue_rank": blue,
            "deficiency": a*b-red-blue,
            "maximum_overlap_different_columns_or_rows_in_each_factor": 1}


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2))
