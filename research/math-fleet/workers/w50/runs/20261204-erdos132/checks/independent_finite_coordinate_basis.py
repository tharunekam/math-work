from fractions import Fraction as F
import sympy as sp
from itertools import product
S,W=sp.symbols('S W'); T=S*S; U=W*W; Z=S+W
for expr in (Z**4-2*(T+U)*Z**2+(T-U)**2,2*Z*S-(Z**2+T-U),2*Z*W-(Z**2+U-T)):
    assert sp.expand(expr)==0
cases=zero=negative=ids=comps=0
for a,b,c,d in product(range(-6,7),range(1,4),range(-6,7),range(1,4)):
    s,w=F(a,b),F(c,d); t,u=s*s,w*w; z=s+w; h=2*z
    if not h: zero+=1; continue
    negative+=h<0
    assert z**4-2*(t+u)*z*z+(t-u)**2==0
    ss=(z*z+t-u)/h; ww=(z*z-t+u)/h
    assert ss==s and ww==w
    ids+=3
    def profile(x,y):
        points=[(x,y),(x+1,y),(x,y+1),(x+1,y+1),(F(0),F(0))]
        return [(i-k)**2+(j-l)**2 for (i,j),(k,l) in product(points,repeat=2)]
    L,R=profile(s,w),profile(ss,ww)
    assert L==R
    for (l,r),(l2,r2) in product(zip(L,R),repeat=2):
        assert (l==l2)==(r==r2) and (l<l2)==(r<r2)
        comps+=1
    cases+=1
print(dict(symbolic_identities=3,cases=cases,zeroGuards=zero,negativeGuards=negative,identities=ids,comparisons=comps))
