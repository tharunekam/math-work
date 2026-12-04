from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
import sympy as sp
import json
p=Path(__file__).resolve().parent
X,T=sp.symbols('X T')
F=X**7-14*X**5+49*X**3-36*X
crit=sp.resultant(F-T,sp.diff(F,X),X)
N={(l,e,r):v for l,e,r,v in (map(int,s.split()) for s in (p/'counts.txt').read_text().splitlines())}
data=[]
for l in sorted({k[0] for k in N}):
 for r in range(2,l):
    A=sp.Poly(crit,T,modulus=l); B=sp.Poly(crit.subs(T,r*T),T,modulus=l)
    if sp.gcd(A,B).degree()>0:continue
    power_sums=[None]+[1+l**e-N[l,e,r] for e in range(1,7)]
    c=[1]
    for k in range(1,7):
        n=-sum(c[i]*power_sums[k-i] for i in range(k))
        assert n%k==0
        c.append(n//k)
    char=sp.Poly(sum(c[i]*X**(12-i) for i in range(7))+sum(c[i]*l**(6-i)*X**i for i in range(6)),X)
    linear=[s for s in range(-isqrt(4*l),isqrt(4*l)+1) if char.rem(sp.Poly(X*X-s*X+l,X)).is_zero]
    factor=sp.factor_list(char)[1]
    data.append(dict(prime=l,residue=r,frobenius=char.all_coeffs(),factor_degrees=[(v.degree(),e) for v,e in factor],elliptic_traces=linear))
pairs=[(a,b) for a in range(1,8) for b in range(a+1,61) if gcd(a,b)==1 and 60%(a*b)==0]
assert len(pairs)==22
out=[]
for a,b in pairs:
    rows=[u for u in data if b%u['prime']==a*u['residue']%u['prime']]
    out.append(dict(a=a,b=b,excludes_elliptic=[u['prime'] for u in rows if not u['elliptic_traces']],irreducibles=[u['prime'] for u in rows if u['factor_degrees']==[(12,1)]]))
print(json.dumps(dict(data=data,ratios=out),default=int,indent=2))
