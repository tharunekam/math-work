#!/usr/bin/env python3
"""Exact central support and sharp multiset examples; no graph realization claimed."""
from fractions import Fraction as Q
from collections import Counter
import json
from math import isqrt
import sympy as sp


def F(l):
    return Q(2,3)*l*(l*l-1)


def unmatched(vals,c):
    C=Counter(vals)
    return sum(max(0,n-C[-c-x]) for x,n in C.items())


checks=Counter()
for m in range(1,81):
    D=Q(4*m**3+2*m,3); U=D/2-m; V=D/2
    assert U>=0 and V>=0 and U+V==Q(4*m**3-m,3)
    for l in range(0,161):
        a=2*l*m*m-D
        assert F(l)>=a+2*m*abs(l-m)
        assert F(l)+2*l>=a+2*m
        odd=(F(l)+F(l+1))/2+Q(l*(l+1),2*l+1)
        assert odd>=(2*l+1)*m*m-D+m
        checks['central_even']+=1; checks['central_alt']+=1; checks['central_odd']+=1
    # Opposite magnitude residue classes: one even path of each type.
    h=1000
    vals=[]
    for i in range(m):
        x=h-Q(m-1,2)+i; vals.extend([x,-x])
    x=h-Q(m,2); vals.append(x)
    for i in range(2*m-1):
        x=-(1-i%2)-x; vals.append(x)
    E=4*sum((abs(x)-h)**2 for x in vals)
    s0,s1=unmatched(vals,0),unmatched(vals,1)
    assert len(vals)==4*m and s0==s1==2
    assert E==m*m*len(vals)-U*s0-V*s1
    assert E/len(vals)==Q(2*m*m+1,6)
    checks['sharp_multisets']+=1
    if m==2:
        checks['nearest_sharp']={'n':len(vals),'S0':s0,'S1':s1,'energy':str(E),'average':str(E/len(vals)),'values':[str(x) for x in vals]}
# Complete conjugate sets of algebraic integers, not adjacency spectra.
x=sp.Symbol('x')
for n in range(2,102):
    d=n*n+1
    assert isqrt(d)**2!=d and isqrt(4*d+1)**2!=4*d+1
    factors=[x*x-x-d,x*x+x-d,x*x-d,x*x+2*x+1-d]
    p=sp.Poly(sp.prod(factors),x)
    assert sp.gcd(p,p.diff()).degree()==0
    assert all(sp.Poly(f,x).is_irreducible for f in factors)
    assert all(6==sp.gcd(p,sp.Poly(p.as_expr().subs(x,-c-x),x)).degree() for c in (0,1))
    # Newton power sums from monic degree-two trace t and determinant b.
    T2=T4=T1=0
    for f in factors:
        _,b1,b=map(int,sp.Poly(f,x).all_coeffs()); t=-b1
        s2=t*t-2*b; s4=s2*s2-2*b*b
        T1+=t; T2+=s2; T4+=s4
    raw=Q(8*d*d-2*d*T2+T4,d)
    assert T1==-2 and raw==12+Q(4,d)
    checks['algebraic_sharp_controls']+=1
print(json.dumps({'passed':True,'checks':dict(checks)},indent=2,sort_keys=True))
