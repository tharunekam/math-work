"""Replay the finite exceptions and test the two-exponent criterion by integer arithmetic."""
from math import gcd, isqrt
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    out=[]
    d=2
    while d*d<=n:
        e=0
        while n%d==0:
            e+=1
            n//=d
        if e:
            out.append([d,e])
        d=3 if d==2 else d+2
    if n>1: out.append([n,1])
    return out

def geometric(x,n,m):
    if n==0: return 1,0
    p,q=geometric(x,n//2,m)
    a,b=p*p%m,(1+p)*q%m
    return (a*x%m,(b+a)%m) if n%2 else (a,b)

def test(u,l,n,a):
    h=u//2
    first=gcd(n,pow(a,u**4,n)-1)
    _,q=geometric(pow(a,h,n),l,n)
    second=gcd(n,q)
    assert gcd(first,second)==1
    direct=pow(a,n-1,n)==1
    assert direct==(first*second==n)
    if direct:
        assert pow(a,u**4*l,n)==1
    return direct

small=[]
for l in range(3,41,2):
    if not prime(l): continue
    n=(16*l)**4+1
    fac=factors(n)
    composite=len(fac)>1 or fac[0][1]>1
    if composite: assert not test(16,l,n,3)
    small.append({'ell':l,'factors':fac,'composite':composite,'base3_pass':pow(3,n-1,n)==1})

rows=[]
for u in [16,32,64]:
    count=checks=passing=0
    for l in range(3,1300,2):
        if not prime(l) or l**3<=u**4 or 512*l*l<=u**4:continue
        n=(u*l)**4+1
        # A small divisor proves compositeness; the test makes no primality assumption on its complement.
        if not any(n%d==0 for d in range(17,1400,8)):continue
        checks+=1
        for a in [2,3,5,7,11,17,41,n-1,n]:
            val=test(u,l,n,a)
            if a==n-1:assert val
            if a==n:assert not val
            passing+=int(val)
            count+=1
    assert checks>0
    rows.append({'u':u,'composites':checks,'comparisons':count,'passing':passing})
print(json.dumps({'u16_small_primes':small,'general_checks':rows,'original_target_verdict':None},indent=2))
