"""All rational shifts for which the octic is identically a square, per selected M,L."""
import hashlib,json
from math import gcd,isqrt
from fractions import Fraction as Q
import sympy as sp
from affine import coeff
X=sp.symbols('B')
D=sp.Matrix([[i**j for j in range(9)] for i in range(9)]).inv()
def diagnostic(m,l):
    def q(b):
        N,d,g,R,cap=coeff(m,l,b)
        return [sp.Rational((R+[0]*4)[i],d*d) for i in range(4)]
    values=[q(b) for b in range(9)]
    polys=[]
    for k in [3,2,1,0]:
        co=D*sp.Matrix([v[k] for v in values]);p=sp.Poly(sum(c*X**i for i,c in enumerate(co)),X,domain=sp.QQ)
        assert p.is_zero or p.degree()<=8-k
        polys.append(p)
    for b in [-1,9]:
        R=q(b)
        assert all(p.eval(b)==R[3-i] for i,p in enumerate(polys))
    group=polys[0]
    for p in polys[1:]:group=group.gcd(p)
    assert not group.is_zero
    roots=list(group.ground_roots())
    return dict(m=m,l=l,residualGcd=[str(v) for v in group.all_coeffs()],rationalShifts=list(map(str,roots)),leadingResidual=[str(v) for v in polys[0].all_coeffs()] if (m,l) in [(1,0),(3,2)] else None)
def main(maxv):
    rows=[]
    for m in range(1,maxv+1):
        for l in range(-m,maxv+1):
            z=m*m+6*m*l+l*l
            if z<=0 or 3*m+l<=0 or (3*m+l)**2<=8*m*m or isqrt(z)**2!=z or gcd(m,l)!=1:continue
            rows.append(diagnostic(m,l))
    return dict(maxMSlope=maxv,maxZCoefficient=maxv,rows=rows,nonempty=[r for r in rows if r['rationalShifts']])
if __name__=='__main__':
    import sys
    print(json.dumps(main(int(sys.argv[1])),separators=(',',':')))
