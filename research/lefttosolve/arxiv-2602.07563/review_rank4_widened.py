"""Independently recover the widened rank-four Cayley coefficients and Hurwitz minors.

Use a backward death queue at an exact unisolvent grid for the coefficients.
Compute determinants by permutation minors, independently of Routh elimination.
"""
from fractions import Fraction as Rat
from functools import cache, reduce
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json
import sys

from sympy import ZZ
from sympy.polys.rings import ring


def queue_mgf(m, n, z):
    next_stage = [Rat(1)] * 6
    for stage in range(4, 0, -1):
        horizon = m - stage
        scale = n - 4 + stage
        if horizon == 0:
            assert stage == 4
            next_stage = [(1-z/scale)**(-h) for h in range(stage+1)]
            continue
        current = []
        for h in range(stage+1):
            death = h*current[-1] if h else Rat(0)
            value = (horizon*next_stage[h+1]+death)/(horizon+h-z*h/scale)
            current.append(value)
        next_stage = current
    return next_stage[1]


def sample_cayley(M, N, s):
    m, n = M+4, N+4
    z = Rat(43*m*n*(s-1), 160*(s+1))
    denominator = prod((m-a)*(n-b)-(4-a-b)*z for a in range(4) for b in range(4-a))
    assert denominator != 0
    result = Rat(160**6*(s+1)**6, (m*n)**4)*denominator*queue_mgf(m, n, z)
    assert result.denominator == 1
    return int(result)


def lagrange_matrix(degree):
    matrix = []
    for j in range(degree+1):
        coeffs = [Rat(1)]
        for k in range(degree+1):
            if k == j:
                continue
            new = [Rat(0)]*(len(coeffs)+1)
            for i, c in enumerate(coeffs):
                new[i] -= c*k/(j-k)
                new[i+1] += c/(j-k)
            coeffs = new
        matrix.append(coeffs)
    return matrix


def main():
    size = 7
    L = lagrange_matrix(size-1)

    def interpolate(values):
        coeffs = [sum(values[j]*L[j][i] for j in range(size)) for i in range(size)]
        assert all(c.denominator == 1 for c in coeffs)
        return list(map(int, coeffs))

    # Interpolate each variable separately. The audited symbolic support of
    # the rank-four recurrence proves the upper degree bound six in all axes.
    by_s = [[interpolate([sample_cayley(M,N,s) for s in range(size)])
             for N in range(size)] for M in range(size)]
    by_n = [[[0]*size for _ in range(size)] for _ in range(size)]
    for M in range(size):
        for s in range(size):
            by_n[M][s] = interpolate([by_s[M][N][s] for N in range(size)])
    plane, _, _ = ring('M,N', ZZ)
    coeffs = []
    for s in range(size-1,-1,-1):
        terms = {}
        for n_degree in range(size):
            for m_degree, value in enumerate(interpolate([by_n[M][s][n_degree] for M in range(size)])):
                if value:
                    terms[m_degree,n_degree] = ZZ(value)
        coeffs.append(plane.from_dict(terms))
    content = reduce(gcd, (int(c) for entry in coeffs for c in entry.values()))
    coeffs = [entry.exquo(plane(content)) for entry in coeffs]

    def hurwitz_minor(k):
        # For entries numbered from zero, row i, column j contains a_(2j+1-i).
        @cache
        def determinant(row, available):
            if not available:
                return plane.one
            answer = plane.zero
            for pos, column in enumerate(available):
                idx = 2*column+1-row
                if 0 <= idx < size:
                    remaining = available[:pos]+available[pos+1:]
                    answer += (-1)**pos*coeffs[idx]*determinant(row+1,remaining)
            return answer
        return determinant(0,tuple(range(k)))

    witnesses = [coeffs[0]]+[hurwitz_minor(k) for k in range(1,7)]
    root = Path(__file__).resolve().parent.parent/'wastlund-rank4'
    original = json.loads((root/'WIDENED_CERTIFICATE.json').read_text())
    # Use the original recurrence only to certify the degree bounds for the
    # unisolvent grid. It does not supply any values to the reconstruction.
    sys.path.insert(0,str(root))
    from check_rank4_bridge import actual, displayed
    recurrence_numerator, _, _, _ = actual()
    assert recurrence_numerator == displayed()[0]
    assert all(4 <= i+k <= 10 and 4 <= j+k <= 10 and 0 <= k <= 6
               for i,j,k in recurrence_numerator)
    checked = []
    for i, (witness, expected) in enumerate(zip(witnesses, original['pivots'])):
        digest = sha256(str(sorted(witness.items())).encode()).hexdigest()
        positive = all(c > 0 for c in witness.values()) and witness[(0,0)] > 0
        assert positive and digest == expected['sha256'] and len(witness) == expected['monomials']
        assert int(witness[(0,0)]) == int(expected['constant'])
        checked.append({'index':i,'sign':'positive on the closed real quadrant',
                        'terms':len(witness),'sha256':digest})
    print(json.dumps({'status':'PASS_INDEPENDENT_EXACT_HURWITZ_MINORS',
          'scaled_radius':'43/40','primitive_content':content,'interpolation_shape':[7,7,7],
          'recurrence_monomials_support_checked':len(recurrence_numerator),
          'exact_coordinate_degree_bound':[6,6,6],
          'physical_queue_mgf_evaluations':343,'reconstruction':'exact tensor Lagrange interpolation',
          'hurwitz_method':'direct leading principal determinant by recursive cofactor expansion',
          'matched_all_polynomial_digests':True,'witnesses':checked}, indent=2))


if __name__ == '__main__':
    main()
