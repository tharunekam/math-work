"""Exact polynomial certificates for planar rigidity from the fourth-order equation.

All polynomial identities have degree at most eight and are checked on an
unisolvent grid. No floating point, approximate evaluations, or CAS required.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from quartic_symbol import determinant

labels = range(2)
rows = [(r, h) for r in labels for h in combinations_with_replacement(labels, 4)]
cols = [(l, z) for l in labels for z in combinations_with_replacement(labels, 3)]

def coefficient_matrix(C):
    """Collect the three contractions 2 K(h,U) + 5 J_k(h,h) - 4 J_h(h,k)."""
    result = [[0] * 8 for _ in rows]
    for r, i, j, k, t, m in product(labels, repeat=6):
        row = rows.index((r, tuple(sorted((i,j,k,t)))))
        contractions = [
            (j, (k,t,m), 2*C[r+i+m]),  # U_m = J_j(k,t,m)
            (m, (k,t,r), 5*C[m+i+j]),  # k_m = C(m,i,j)
            (i, (j,m,r), -4*C[m+k+t]),
        ]
        for a, triple, coefficient in contractions:
            col = cols.index((a, tuple(sorted(triple))))
            result[row][col] += coefficient
    return result

def delete(matrix, omitted):
    return [row for i, row in enumerate(matrix) if i not in omitted]

def derivative_minor(matrix, perturbation, omitted):
    base = delete(matrix, omitted)
    change = delete(perturbation, omitted)
    return sum(determinant(base[:i] + [change[i]] + base[i+1:]) for i in range(8))

def check_tangency(point, generator, dropped_rows, direction, expected):
    M = coefficient_matrix(point)
    assert all(sum(e*w for e,w in zip(row,generator))==0 for row in M)
    D = coefficient_matrix(generator[4*direction:4*direction+4])
    assert derivative_minor(M,D,dropped_rows)==expected and expected
    # A nonzero first derivative of an 8-minor forces base rank >= 7.
    # The displayed nonzero null vector supplies rank <= 7.

def main():
    witnesses = json.loads(Path(__file__).with_name('planar-combinations.json').read_text())
    for x,y in product(range(9),repeat=2):
        M = coefficient_matrix((1-x,y,x,-y))
        for witness,out in zip(witnesses,(y,x*x-x),strict=True):
            value = sum(s['coefficient']*determinant(delete(M,s['omitted_rows']))
                        for s in witness['summands'])
            assert value==witness['scale']*out
        T = coefficient_matrix((x,y,-x,-y))
        assert determinant(T[:8])==10368*(x*x+y*y)**3*(21*x*x+5*y*y)
    check_tangency((1,0,0,0), (0,0,0,0,0,0,0,1), (4,8), 1, 5040)
    check_tangency((0,0,1,0), (-2,0,-4,0,0,-1,0,8), (5,6), 0, 16320)
    return {
        'matrix_shape':[10,8],
        'slice_coordinates':['1-x','y','x','-y'],
        'certified_normalized_polynomials':['y','x^2-x'],
        'minor_term_counts':[len(w['summands']) for w in witnesses],
        'identity_degree_bound':8,
        'integer_grid_side':9,
        'tracefree_minor':'10368*(a^2+b^2)^3*(21*a^2+5*b^2)',
        'exceptional_minor_derivatives':[5040,16320],
    }

if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
