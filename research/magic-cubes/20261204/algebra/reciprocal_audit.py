"""Independent finite-field and dynamical height controls for the reciprocal audit."""
from fractions import Fraction as F
from math import gcd
from collections import Counter
from itertools import product
from sympy import Poly, Symbol

def field_count(f):
    p=7
    n=len(f)-1
    s=Symbol('s')
    assert Poly(sum(v*s**i for i,v in enumerate(f)),s,modulus=p).is_irreducible
    zero=(0,)*n
    one=(1,)+(0,)*(n-1)
    def mul(a,b):
        c=[0]*(2*n-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        for k in range(len(c)-1,n-1,-1):
            for j in range(n):
                c[k-n+j]-=c[k]*f[j]
        return tuple(v%p for v in c[:n])
    points=list(product(range(p),repeat=n))
    cubes={a:mul(a,mul(a,a)) for a in points}
    mult=Counter(cubes.values())
    count=0
    for t in points:
        a=mul(cubes[t],cubes[t])
        z=((a[0]+1)%p,)+a[1:]
        count+=mult[z]
    return count+mult[one]

def D(point):
    a,b=point
    n=a**4+18*a*a*b*b-27*b**4
    d=8*a**3*b
    g=gcd(n,d)
    assert g<=216
    if d<0:g=-g
    elif not d and n<0:g=-g
    return n//g,d//g

def small():
    vals={(1,0)}|{(a,b) for b in range(1,7) for a in range(-6,7) if gcd(a,b)==1}
    pre=[];steps=Counter();bad=[]
    for val in sorted(vals):
        seen=set();p=val
        for j in range(4):
            if p in seen:
                pre.append(val);break
            seen.add(p)
            H=max(map(abs,p))
            # (h(D^j(w))-log(6))/4^j >= log(7/6).
            if H*6**(4**j)>=6*7**(4**j):
                steps[j]+=1;break
            p=D(p)
        else:bad.append(val)
    print('rational projective inputs max height 6',len(vals),'certified lower bound by iteration',sorted(steps.items()),'preperiodic',pre,'unresolved',bad)
    assert not bad

if __name__=='__main__':
    counts=[field_count(f) for f in [(0,1),(1,0,1),(1,0,1,1),(1,0,0,1,1)]]
    print('point counts by independent finite-field multiplication',counts)
    assert counts==[6,48,384,2496]
    small()

