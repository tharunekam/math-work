"""Separate every second-Picard product within the CM torsion bound."""
from array import array
from itertools import combinations_with_replacement
import numpy as np
from sympy import isprime
from picard_corner_search import add,mul
p=2**61-1;t=17
assert isprime(p)
f=(t*t-81)*(t*t+15);d=-12*f;c=2304*f*f
def A(t):
    X=4*(t-9)*(t-3)*(t*t+15)%p
    Y=8*(t-9)*(t*t+15)*(t**3-9*t*t+21*t-81)%p
    assert (Y*Y-X**3-c)%p==0
    T=((X+4*c*pow(X,-2,p))%p,Y*(1-8*c*pow(X,-3,p))%p)
    assert (T[1]**2-T[0]**3+432*d*d)%p==0
    return T
P,Q=A(t),A(-t)
idx=[(a,b) for a in range(-36,37) for b in range(-36,37) if 0<9*a*a-12*a*b+9*b*b<=6400]
u={a:mul(a,P,p) for a in range(-36,37)};v={b:mul(b,Q,p) for b in range(-36,37)}
z=[]
for a,b in idx:
    R=add(u[a],v[b],p);assert R is not None and R[0]
    l=(R[1]-36*d)*pow(6*R[0]%p,-1,p)%p;assert l
    z.append(l)
vals=array('Q',(x*y%p for x,y in combinations_with_replacement(z,2)))
s=np.frombuffer(vals,dtype=np.uint64);s.sort()
assert np.all(s[:-1]!=s[1:])
print('prime',p,'t',t,'vectors',len(idx),'distinct products',len(s))
