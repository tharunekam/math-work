"""Independent finite replay: sieve, matrix powering, balanced products."""
from fractions import Fraction as Q
from math import isqrt, prod

N=10_000_000
s=bytearray(b'\1')*(N+1); s[:2]=b'\0\0'
for p in range(2,isqrt(N)+1):
    if s[p]: s[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)

def mul(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])

def lucas(n):
    a=(1,0,0,1); b=(1,1,1,0)
    while n:
        if n&1: a=mul(a,b)
        b=mul(b,b); n//=2
    return a[0]+a[3]

rows=[(5,2,5,19),(7,2,7,41),(11,2,16,136),(13,3,22,213),(17,3,35,439),(19,4,42,592),(23,5,58,992),(29,6,87,1863),(31,5,97,2234),(37,7,133,3622),(41,7,160,4798),(43,8,173,5468)]
assert [r[0] for r in rows]==[i for i in range(5,47) if s[i]]
for ell,*hs in rows:
    mass=Q(0)
    for j,h in enumerate(hs,1):
        q=ell**j
        vals=[]; k=0
        while len(vals)<=h:
            k+=1; p=2*q*k+1
            if p%5 not in (1,4): continue
            if j<=2:
                assert p<=N
                if not s[p]: continue
            vals.append(p)
        a=lucas(3*q); b=lucas(3*q//ell)
        assert a%b==0 and prod(vals[:-1])*b<=a<prod(vals)*b
        mass+=Q(2*h,q-q//ell)
    assert mass<(2 if ell in (5,7) else 1)
for j,a in enumerate([Q(11,20),Q(27,100),Q(9,50)],1):
    q=47**j; v=q-q//47
    B=4*q*q*int(a*v/4)
    assert Q(B)**a.numerator > Q(13,8)**(12*a.denominator)*Q(v+1,v)**(4*a.denominator)
print('PASS: independent sieve/matrix replay of 36 capacity rows and three exact thresholds')
