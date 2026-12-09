"""Exact first and second jet checks for the harmonic binary cubic in dimension three."""
from itertools import combinations_with_replacement, product
import json
from sympy import Matrix, zeros

n = 3
V = range(n)
triples = list(combinations_with_replacement(V, 3))
directions = [(a,b,1) for a in range(5) for b in range(5-a)]
slots = [(l,t) for l in V for t in triples]

def tensors(coords):
    return [[[coords[triples.index(tuple(sorted((a,b,c))))] for c in V] for b in V] for a in V]

def apply(c, u, v):
    return [sum(c[i][j][k]*u[j]*v[k] for j,k in product(V, repeat=2)) for i in V]

def design(coords):
    c = tensors(coords)
    cols = []
    for l,t in slots:
        b = tensors([int(s == t) for s in triples])
        col = []
        for h in directions:
            k = apply(c,h,h)
            j = apply(b,h,h)
            a = apply(c,h,j)
            d = apply(b,h,k)
            col.extend(2*h[l]*a[i]+5*k[l]*j[i]-4*h[l]*d[i] for i in V)
        cols.append(col)
    return Matrix(cols).T

def flatten(coords):
    T = tensors(coords)
    return Matrix([[T[i][j][k] for i in V] for j,k in combinations_with_replacement(V,2)])

def lin_test(fn, deriv, rker, lker):
    return [v for k in V for v in lker * fn(deriv[10*k:10*(k+1)]) * rker]

def audit():
    coords = [-1,0,0,1,0,0,0,0,0,0]
    M = design(coords)
    F = flatten(coords)
    K = Matrix.hstack(*M.nullspace())
    L = Matrix.hstack(*M.T.nullspace()).T
    FK = Matrix.hstack(*F.nullspace())
    FL = Matrix.hstack(*F.T.nullspace()).T
    Q = Matrix([lin_test(design,vec,K,L) for vec in K.columnspace()]).T
    B = Matrix([lin_test(flatten,vec,FK,FL) for vec in K.columnspace()]).T
    assert (Q.rank(), B.rank(), Q.col_join(B).rank()) == (1, 1, 1)
    assert M.rank() == 28 and F.rank() == 2
    # Differentiate P_C(DC)=0. A Hessian has two symmetric spatial slots.
    pairs = list(combinations_with_replacement(V, 2))
    hessian = zeros(135, 60)
    for k,l in product(V, repeat=2):
        col = 10*pairs.index(tuple(sorted((k,l))))
        hessian[45*k:45*(k+1), col:col+10] += M[:, 10*l:10*(l+1)]

    def term(u, v):
        return Matrix.vstack(*(design(u[10*k:10*(k+1)])*v for k in V))

    j, m = K.columnspace()
    columns = Matrix.hstack(term(j,j), term(j,m)+term(m,j), term(m,m))
    rank = lambda A: A.to_DM().rank()
    hessian_rank = rank(hessian)
    augmented_rank = rank(hessian.row_join(columns))
    assert (hessian_rank, augmented_rank) == (59, 62)
    # Thus j^2, jm, m^2 coefficients must all vanish modulo the Hessian image.
    result = {
        "sample_vectors": len(directions),
        "design_shape": list(M.shape),
        "symbol_rank": M.rank(),
        "flattening_rank": F.rank(),
        "rank_tangent_restrictions_on_symbol_kernel": [Q.rank(), B.rank(), Q.col_join(B).rank()],
        "hessian_shape": list(hessian.shape),
        "hessian_rank": hessian_rank,
        "with_three_quadratic_columns_rank": augmented_rank,
        "rational_symbol_kernel_basis": [list(map(int,z)) for z in (j,m)]
    }
    print(json.dumps(result, indent=2))
if __name__ == '__main__':
    audit()
