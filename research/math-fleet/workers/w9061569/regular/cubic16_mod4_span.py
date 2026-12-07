"""Polynomial-time Z/4 obstruction for the seven residual connected cubic leaves.

Let R reduce a symmetric mod-4 root with even diagonal of M=3I+J-L.
Its rows have even parity (they have norm 0 mod 2) and R commutes with
L mod 2, since R commutes with its square M and with J. Let S be the
binary vector space of all matrices satisfying these linear conditions
and symmetry with zero diagonal.

On S consider the quadratic map Q which records the upper-triangle
off-diagonal entries of R^2 modulo 2, followed by the second binary
digit of every row weight. The latter is binomial(weight,2) modulo 2,
a quadratic form in the row bits. Squaring a mod-4 entry yields its
parity, so every realizable root maps to (offdiag(M),0). For any basis
b_i of S the image lies in the linear span of Q(b_i) and Q(b_i+b_j),
i<j. A parity functional that annihilates these O(dim(S)^2) test
vectors but evaluates to 1 on the target directly certifies exclusion.
This relaxation uses no root enumeration and gives a polynomial-time
necessary test for larger leave matrices as well.

Pair coordinates in the printed witnesses are zero-based vertex
indices; single indices in 'row_weights' denote the second bit of
that row's weight. Together the selected coordinates define an XOR.
"""
from itertools import combinations
import json

from cubic16_mod4 import SURVIVORS, graph6


def linear_space(leave, pairs):
    n = len(leave)
    slots = {edge:1 << t for t, edge in enumerate(pairs)}

    def slot(i,j):
        return slots.get((min(i,j),max(i,j)), 0)

    equations = [sum(slot(i,h) for h in range(n)) for i in range(n)]
    for i,j in pairs:
        eq = 0
        for h in range(n):
            if leave[j] >> h & 1:
                eq ^= slot(i,h)
            if leave[i] >> h & 1:
                eq ^= slot(j,h)
        equations.append(eq)
    pivots = {}
    for eq in equations:
        while eq:
            t = eq.bit_length()-1
            if t not in pivots:
                pivots[t] = eq
                break
            eq ^= pivots[t]
    basis = []
    for free in sorted(set(range(len(pairs)))-set(pivots)):
        coeff = 1 << free
        for t,eq in sorted(pivots.items()):
            if (coeff & eq).bit_count()%2:
                coeff |= 1 << t
        assert all((coeff & eq).bit_count()%2 == 0 for eq in equations)
        mat = [0]*n
        for t,(i,j) in enumerate(pairs):
            if (coeff >> t) & 1:
                mat[i] |= 1 << j
                mat[j] |= 1 << i
        basis.append(mat)
    return basis


def quadratic(matrix, pairs):
    out = sum(((matrix[i] & matrix[j]).bit_count()%2) << t
              for t,(i,j) in enumerate(pairs))
    return out | sum(((row.bit_count()//2)%2) << (len(pairs)+i)
                     for i,row in enumerate(matrix))


def separation(columns, target, num_rows):
    """Find a dual witness by row reduction with tracked equation combinations."""
    pivots = {}
    cert = None
    for i in range(num_rows):
        row = sum(((v >> i) & 1) << j for j,v in enumerate(columns))
        support = 1 << i
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = (row,support)
                break
            eq,log = pivots[j]
            row ^= eq
            support ^= log
        if not row and (support & target).bit_count()%2:
            if cert is None or support.bit_count() < cert.bit_count():
                cert = support
    if cert is not None:
        assert (cert & target).bit_count()%2 == 1
        assert all((cert & v).bit_count()%2 == 0 for v in columns)
    return len(pivots),cert


def proof(code):
    leave = graph6(code)
    n = len(leave)
    assert all(row.bit_count() == 3 for row in leave)
    pairs = list(combinations(range(n),2))
    d = len(pairs)
    basis = linear_space(leave,pairs)
    cols = [quadratic(b,pairs) for b in basis]
    cols.extend(quadratic([x^y for x,y in zip(a,b)],pairs)
                for a,b in combinations(basis,2))
    target = sum((1 ^ ((leave[i] >> j)&1)) << t for t,(i,j) in enumerate(pairs))
    weak,weak_witness = separation(cols,target,d)
    strong,strong_witness = separation(cols,target,d+n)
    cert = weak_witness if weak_witness is not None else strong_witness
    assert cert is not None
    return {"graph6":code, "linear_dimension":len(basis),
            "mod2_span_rank":weak, "mod4_span_rank":strong,
            "first_excluding_modulus":2 if weak_witness is not None else 4,
            "pair_coordinates":[p for t,p in enumerate(pairs) if (cert >> t)&1],
            "row_weights":[i for i in range(n) if (cert >> (d+i))&1]}


if __name__ == "__main__":
    rows = [proof(code) for code in SURVIVORS]
    assert [v["first_excluding_modulus"] for v in rows] == [2,2,4,2,2,2,2]
    print(json.dumps(rows,indent=2))
