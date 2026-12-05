"""Outward rational enclosures of logarithms of positive quadratic numbers."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
K=10**190
def ceil(a,b):return -((-a)//b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def scale(a,k):return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])
def mulpos(a,b):return a[0]*b[0]//K,ceil(a[1]*b[1],K)
def ratio(a,b):
    assert b[0]>0
    v=[Q(x,y) for x in a for y in b]
    return min(v),max(v)
def sqrt_scaled(D):
    n=isqrt(D*K*K);return n,n+int(n*n!=D*K*K)
def log_reduced(p,q):
    assert q<=p<=2*q
    a,b=p-q,p+q;z=(a*K//b,ceil(a*K,b));z2=mulpos(z,z);term=z
    lo=hi=0
    for i in range(224):
        j=2*i+1;lo+=2*term[0]//j;hi+=ceil(2*term[1],j)
        term=mulpos(term,z2)
    return lo,hi+3*term[1]
LOG2=log_reduced(2,1)
@lru_cache(maxsize=15000)
def log_rational(p,q):
    assert p>0 and q>0
    k=p.bit_length()-q.bit_length()
    if k>=0:
        if p<q<<k:k-=1
    elif (p<<(-k))<q:k-=1
    a,b=(p,q<<k) if k>=0 else (p<<(-k),q)
    return add(log_reduced(a,b),scale(LOG2,k))
@lru_cache(maxsize=30000)
def quadratic_log(x,y,d):
    l,h=add((x*K,x*K),scale(sqrt_scaled(d),y))
    assert l>0
    return log_rational(l,K)[0],log_rational(h,K)[1]
def convergents(x):
    A,B,C,D=0,1,1,0;p,q=x.numerator,x.denominator
    while q:
        t,r=divmod(p,q);p,q=q,r
        A,B=B,t*B+A;C,D=D,t*D+C
        yield B,D
def reduced_bound(tau,mu,M):
    mid=(tau[0]+tau[1])/2
    for p,q in convergents(mid):
        if q<10**60:continue
        if q>10**115:break
        k=round(q*(mu[0]+mu[1])/2)
        low=min(abs(q*a-k) for a in mu)
        # Both endpoints must stay on the same side of the nearest integer.
        if (q*mu[0]-k)*(q*mu[1]-k)<0:continue
        if max(abs(q*a-k) for a in mu)>Q(1,2):continue
        high=max(abs(q*a-p) for a in tau)
        if low-M*high>Q(1,1000):return p,q,k
    raise ValueError('unresolved inhomogeneous approximation')
