"""Extract exact projective spectra from saturated homogeneous Gram relations."""
import json
from fractions import Fraction
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd, lcm
from pathlib import Path

from sympy import Matrix, Poly, QQ, Rational, Symbol

root = Path(__file__).resolve().parent
rows = json.loads((root / 'saturated-four-distance-ideals.json').read_text())
t = Symbol('t')


def extract(row):
    k = row['k']
    dim = row['quotient'][1]
    if dim != row['quotient'][2]:
        return dict(id=row['id'], dimension=None, homogeneous_dimensions=row['quotient'])
    monomials = {d:list(combinations_with_replacement(range(k), d)) for d in (2,3)}
    projection = {}
    standard = {}
    for d, tag in [(2,'quadratic'),(3,'cubic')]:
        M = monomials[d]
        basis = [[int(v) for v in r] for r in row[tag]]
        pivots = {next(i for i,v in enumerate(r) if v):r for r in basis}
        free = [i for i in range(len(M)) if i not in pivots]
        assert len(free)==dim
        standard[d] = [M[i] for i in free]
        for i,m in enumerate(M):
            if i in free:
                v = [int(i==j) for j in free]
            else:
                r = pivots[i]
                assert all(r[p]==0 for p in pivots if p!=i)
                v = [Rational(-r[j],r[i]) for j in free]
            projection[m] = Matrix(v)
    lifts = [Matrix.hstack(*(projection[tuple(sorted((i,)+m))] for m in standard[2])) for i in range(k)]
    normalizer = lifts[0].inv()
    matrices = [normalizer*M for M in lifts]
    assert all(A*B==B*A for A in matrices for B in matrices)
    unit = projection[(0,0)]
    choices = [[int(j==i) for j in range(k)] for i in range(1,k)]
    choices += [[j**d for j in range(k)] for d in [1,2,3]]+[[2**j for j in range(k)]]
    best=None
    for generator in choices:
        Y=sum((a*M for a,M in zip(generator,matrices,strict=True)),Matrix.zeros(dim))
        powers=[unit]
        for i in range(dim):
            powers.append(Y*powers[-1])
        basis=Matrix.hstack(*powers[:-1])
        if not basis.det():
            continue
        inverse=basis.inv()
        recurrence=inverse*powers[-1]
        poly=Poly(t**dim-sum(c*t**i for i,c in enumerate(recurrence)),t,domain=QQ)
        coordinates=[]
        for M in matrices:
            coeff=inverse*M*unit
            coordinates.append(Poly(sum(v*t**i for i,v in enumerate(coeff)),t,domain=QQ))
        fields=[]
        for factor,power in poly.factor_list()[1]:
            factor=factor.clear_denoms(convert=True)[1].primitive()[1]
            if factor.LC()<0:
                factor=-factor
            deg=factor.degree()
            lead=int(factor.LC())
            modulus=[int(factor.nth(i))*lead**(deg-1-i) for i in range(deg)]
            ratios=[[Fraction(c.rem(factor).nth(i))/lead**i for i in range(deg)] for c in coordinates]
            den=lcm(*(a.denominator for v in ratios for a in v))
            nums=[[int(a*den) for a in v] for v in ratios]
            common=reduce(gcd,[abs(a) for v in nums for a in v],0)
            nums=[[a//common for a in v] for v in nums]
            fields.append(dict(modulus=modulus,ratios=nums,defining_factor=([int(factor.nth(i)) for i in range(deg+1)]),power=int(power)))
        score=max([abs(j) for f in fields for v in f['ratios'] for j in v]+[abs(j) for f in fields for j in f['modulus']])
        if best is None or score<best[0]:
            best=(score,dict(id=row['id'],n=row['n'],k=k,dimension=dim,primitive_linear_form=generator,fields=fields))
        if score<=16:
            break
    if best is None:
        raise ArithmeticError(f"no primitive element found at root {row['id']}")
    return best[1]


if __name__=='__main__':
    result=[extract(row) for row in rows]
    print(json.dumps(result,separators=(',',':')))
