"""Eliminate the two endpoint-root assignments for every normalized collision path."""
import json
import sympy as S
from itertools import permutations
u,w=S.symbols('u w')
K=[u,S.Integer(1),w]
p=(1+u)*(1+w);q=1-u*w
remaining=[u*u/(u+1)-q/p,w*w/(w+1)-q/p]
branch=[k-k*k/(sum(K)-k) for k in K]
cases=[]
for i,j in permutations(range(3),2):
    eqs=[S.factor(S.together(x-y).as_numer_denom()[0]) for x,y in zip(remaining,[branch[i],branch[j]])]
    res=S.factor(S.resultant(*eqs,w))
    roots=list(S.Poly(res,u).ground_roots())
    exceptional={}
    for a in roots:
        if a in {-1,0,1}:continue
        pol=S.Poly(S.gcd(*(z.subs(u,a) for z in eqs)),w)
        ys=list(pol.ground_roots())
        assert all(b in {a,-1,0,1} for b in ys)
        exceptional[str(a)]=str(pol.as_expr())
    cases.append(dict(assignment=[i,j],equations=list(map(str,eqs)),
        resultant=str(res),rational_roots=list(map(str,roots)),exceptional_gcd=exceptional))
print(json.dumps(cases,indent=2))
