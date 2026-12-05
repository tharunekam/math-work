#!/usr/bin/env python3
"""Fixed exact certificates for the unbounded component theorems."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, factorial, isqrt
from pathlib import Path
import csv

rows=list(csv.DictReader(open(Path(__file__).with_name('wheel-min.csv'))))
rank=[F(2*int(r['min_h']),int(r['j'])) for r in rows]
assert len(rank)==5760 and all(x>=5 for x in rank[199:])
assert sum(F(1,factorial(i)) for i in range(11))+F(12,11*factorial(11))<F(271829,100000)
assert F(16181,10000)**2-F(16181,10000)-1>0

def cert(D0,a,wheel=True):
    a=F(a); c=F(1)
    if wheel:
        K=min(2000,int(a*D0)); assert K>=1
        P=prod(rank[:K]); hi=min(501,1+int(100*min([F(5)]+rank[K:200]))); lo=100
        while hi-lo>1:
            m=(hi+lo)//2
            if P>=F(m,100)**K:lo=m
            else:hi=m
        c=F(lo,100)
        assert P>=c**K and c<=5 and all(v>=c for v in rank[K:200])
    base=c*(D0-1)*a*D0/F(271829,100000)
    e=2*a
    assert base>=1
    assert base.numerator**e.numerator*10000**(6*e.denominator)>=base.denominator**e.numerator*16181**(6*e.denominator)

def component(bounds,coeff):
    V=frozenset(range(len(bounds)))
    supports=[frozenset(s) for k in range(1,len(V)+1) for s in combinations(range(len(V)),k)]
    assert len(supports)==len(coeff)
    a=dict(zip(supports,[F(x,10000) for x in coeff]))
    for S,x in a.items():cert(prod(bounds[i] for i in S),x)
    z={i:1-a[frozenset([i])] for i in V}
    b={S:min(F(1),x/prod(z[i] for i in S)) for S,x in a.items() if len(S)>=2}
    used=set(); budget=F(0)
    for S in b:
        if S in used:continue
        C=V-S
        if C in b:
            budget+=b[S]+b[C]-b[S]*b[C];used.update([S,C])
        else:budget+=b[S];used.add(S)
    print('component',bounds,'budget',budget)
    return budget

def isprime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert [n for n in range(199,228) if isprime(n)]==[199,211,223,227]
assert component((199,211,223,227),[1605,1584,1566,1559,748,744,743,740,739,735,487,486,484,483,359])<1
# Preserve the first failed budget as a negative experiment (not a cover).
assert component((197,199,211,223),[1608,1605,1584,1566,753,749,745,748,744,740,491,489,487,487,362])>1
assert component((16384,)*5,[825]*5+[399]*10+[262]*10+[195]*5+[155])<1
assert component((67108864,)*6,[431]*6+[210]*15+[139]*20+[103]*15+[83]*6+[69])<1
# Complete factorizations of the first-level Lucas numbers from recovered work.
def fib(n):
    a,b=0,1
    for _ in range(n):a,b=b,a+b
    return a
fac={7:[29,211],11:[199,9901],13:[79,521,859],17:[919,3469,3571],19:[229,9349,95419],23:[139,461,691,1485571]}
for q,ps in fac.items():
    assert fib(3*q-1)+fib(3*q+1)==4*prod(ps)
    assert all(isprime(p) for p in ps) and len(set(ps))==len(ps) and F(len(ps),q)<=F(1,3)
cert(29,F(1,3),False);cert(77,F(1,4),False)
a,b,c=F(983,10000),F(113,2500),F(73,2500)
for j,x in enumerate([a,b,c],1):cert(2**(13*j),x,False)
g,z=F(2,3),1-a;x,y=a/(g*z),b/z**2
u=3*(x+y-x*y)+3*b/(g*z**2)+c/z**3+c/(g*z**3)
assert u<1;print('one small, three >=2^13',u)
a,b=F(49,2000),F(119,10000)
for j,x in enumerate([a,b],1):cert(2**(46*j),x,False)
g,z=F(7,36),1-a
u=6*a/(g*z)+3*b/(g*z*z)+b/(z*z)
assert u<1;print('two small, two >=2^46',u)
assert F(18,700000)<F(1,38000)
print('PASS all fixed unbounded-family arithmetic certificates')
