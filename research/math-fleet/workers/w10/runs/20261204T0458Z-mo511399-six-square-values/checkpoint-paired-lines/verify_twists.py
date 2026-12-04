from math import gcd
from pathlib import Path
import json
import sympy as S
from twist_collisions import squareclass,sf
t=S.Symbol('t')
def exact(u,v,d):
    x=S.Rational(u,d)*t+S.Rational(v,d)
    p=S.Poly((1+x)*(1+t*x)*(1+(t-1)**2*x),t,domain=S.QQ)
    c,terms=p.sqf_list()
    E=S.Poly(1,t,domain=S.QQ)
    for e,k in terms:
        if k%2:E*=e
    den,ep=E.clear_denoms(convert=True);cont,prim=ep.primitive()
    z=[int(w)for w in reversed(prim.all_coeffs())]
    return (sf(u*d),*z)
vals=[(u,v,d)for d in range(1,6)for u in range(1,7)if gcd(u,d)==1 for v in range(-8,9)]
for q in range(-12,13):
    if q:
        r=S.Rational(q*q,4);vals.append((int(r.p),q*int(r.q),int(r.q)))
for h in range(1,9):
    p=S.Rational(2,h**3);q=-S.Rational(3,h*h)-p;den=int(S.ilcm(p.q,q.q));vals.append((int(p*den),int(q*den),den))
vals=sorted(set(vals))
for row in vals:assert squareclass(*row)==exact(*row),row
p=Path(__file__).with_name('twist-independent.json');p.write_text(json.dumps({'checked':len(vals),'oracle':'Full rational univariate polynomial expansion and Euclidean square-free decomposition, including double quadratic/cubic and common-root loci.'},indent=2)+'\n')
print(len(vals))
