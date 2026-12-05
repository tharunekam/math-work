"""Exact univariate sign decomposition for the two rational marks on -1<t<0."""
import json
import sympy as S
from fractions import Fraction

t=S.symbols("t")
rs=[S.Integer(-1),-1/(12*t+7),-1/(12*t*t+19*t+8)]
marks=[t,4*t+1]
all_polys=set()
data=[]
for pole in [-1,0,1,2]:
    chart=lambda x:x if pole<0 else S.cancel(1/(x-rs[pole]))
    B=rs if pole<0 else [S.Integer(0)]+[chart(x) for i,x in enumerate(rs) if i!=pole]
    tests=[]
    for v in map(chart,marks):
        for b in B:
            for c in B:
                numerator,denominator=S.cancel(v-2*b+c).as_numer_denom()
                numerator=S.Poly(numerator,t);denominator=S.Poly(denominator,t)
                # Positive sign iff the integer product is positive, away from poles.
                P=numerator*denominator
                if P.is_zero: raise ValueError('unexpected identically zero inequality')
                for pp,e in S.factor_list(P)[1]:
                    all_polys.add(pp.monic().as_expr())
                tests.append(P)
    data.append(tests)
polys=[S.Poly(p,t,domain=S.QQ) for p in sorted(all_polys,key=str)]
roots=S.polys.polytools.intervals(polys,eps=S.Rational(1,10**7),inf=-1,sup=0)
intervals=[]
for ((a,b),mult) in roots:
    if b<=-1 or a>=0:continue
    assert -1<a<=b<0
    intervals.append((a,b))
assert all(intervals[i][1]<intervals[i+1][0] for i in range(len(intervals)-1))
samples=[(a+b)/2 for a,b in zip([-1]+[h for l,h in intervals],[l for l,h in intervals]+[0])]
feasible=[]
for q in samples:
    for i,tests in enumerate(data):
        signs=[S.sign(p.eval(q)) for p in tests]
        assert 0 not in signs
        if len(set(signs))==1:feasible.append([str(q),i-1,int(signs[0])])
print(json.dumps(dict(polynomial_factors=len(polys),critical_interior_roots=len(intervals),open_cells=len(samples),defining_factors=[str(p.as_expr()) for p in polys],isolating_intervals=[[str(a),str(b)] for a,b in intervals],feasible=feasible)))
