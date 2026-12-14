from fractions import Fraction as F
from math import comb
from functools import lru_cache
from itertools import product
S=10**15
hist=[12,107,4,2,1,0]
def rate(x):
    return None if x==1 else x/(1-x)
def bounds(groups):
    if any(e==0 and n for e,n in groups): return 0,0
    groups=[(e,n) for e,n in groups if e is not None and n]
    lo=hi=0
    for ks in product(*(range(n+1) for e,n in groups)):
        coeff=1
        d=F(1)
        for k,(e,n) in zip(ks,groups):
            d+=k*e
            coeff*=(-1)**k*comb(n,k)
        v=coeff*S*d.denominator
        lo+=v//d.numerator
        hi+=-(-v//d.numerator)
    return lo,hi
@lru_cache(None)
def G(x,y):
    b,c=rate(x),rate(y)
    a=[(None if c is None else 3*c,1),(None if b is None else 1+2*b,3)]
    return sum(2*v*bounds(a+[(F(3),5-j)])[1] for j,v in enumerate(hist) if v)
@lru_cache(None)
def H(x):
    b=rate(x)
    return bounds([(F(2),1),(None if b==0 else 1+(0 if b is None else 2/b),6)])[1]
@lru_cache(None)
def J(y):
    c=rate(y)
    return bounds([(None if c==0 else 2+(0 if c is None else 1/c),6)])[1]
den=9**5-9
def UB(a,b,c,d):
    return 120*(101*S+G(b,d))+7560*H(a)+5040*J(c)
lower=F(53999159066814948334064151875756070572826760848160,10**50)
cutoff=(lower+F(1,100000))*S*den
stack=[(F(0),F(1),F(0),F(1))]
n=0
maxleaf=0
while stack:
    a,b,c,d=stack.pop()
    u=UB(a,b,c,d)
    n+=1
    if u<=cutoff:
        maxleaf=max(maxleaf,u)
        continue
    assert n<100000
    if b-a>=d-c:
        m=(a+b)/2
        stack.extend([(a,m,c,d),(m,b,c,d)])
    else:
        m=(c+d)/2
        stack.extend([(a,b,c,m),(a,b,m,d)])
assert n==50851
assert maxleaf==31881693886432216680
upper=F(maxleaf,S*den)
assert upper==F(265680782386935139,492000000000000000)
assert upper-lower<F(1,100000)
print(n,lower,upper)
