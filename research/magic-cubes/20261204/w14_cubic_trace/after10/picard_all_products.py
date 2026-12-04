"""Finite-field separation of every first-Picard product on the torsion-bound ellipse."""
from itertools import combinations_with_replacement
from picard_corner_search import models,add,mul
from sympy import isprime
p=2**61-1;t=17
assert isprime(p)
d,P,Q=models(t);assert d%p
P,Q=(tuple(v%p for v in pt) for pt in [P,Q])
idx=[(a,b) for a in range(-24,25) for b in range(-24,25) if 0<4*a*a-2*a*b+4*b*b<=1825]
u={a:mul(a,P,p) for a in range(-24,25)};v={b:mul(b,Q,p) for b in range(-24,25)}
z=[]
for a,b in idx:
    R=add(u[a],v[b],p);assert R is not None and R[0]
    f=(R[1]-36*d)*pow(6*R[0]%p,-1,p)%p;assert f
    z.append(f)
seen=set()
for i,j in combinations_with_replacement(range(len(idx)),2):
    v=z[i]*z[j]%p
    if v in seen:raise AssertionError((i,j))
    seen.add(v)
print('prime',p,'t',t,'vectors',len(idx),'distinct products',len(seen))
