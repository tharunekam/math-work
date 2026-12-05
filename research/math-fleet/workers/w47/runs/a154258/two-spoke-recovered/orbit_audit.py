#!/usr/bin/env python3
"""Independent direct state recurrence audit, p<=10000; not an exhaustive proof of the theorem."""
from collections import Counter
from math import gcd

def primes(N):
    s=bytearray(b'\1')*(N+1); s[:2]=b'\0\0'
    for i in range(2,int(N**.5)+1):
        if s[i]:s[i*i::i]=b'\0'*((N-i*i)//i+1)
    return [i for i in range(3,N+1) if s[i]]

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:f[d]=f.get(d,0)+1;n//=d
        d+=1
    if n>1:f[n]=1
    return f

def orbit(p):
    a,b=0,1; xs=[]
    while True:
        xs.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,1):return xs

def fibmod(n,m):
    if n==0:return 0,1
    a,b=fibmod(n//2,m)
    c=a*(2*b-a)%m;d=(a*a+b*b)%m
    return (d,(c+d)%m) if n%2 else (c,d)

N=10000
rows=Counter(); groups=Counter()
for p in primes(N):
    xs=orbit(p); T=len(xs); rows['periods']+=1
    if p==5:assert T==20
    if T%2 or T%4==0 or T%9==0:continue
    D=T//gcd(T,6); f=factor(D)
    if not f or min(f)<7 or len(f)>2 or max(f.values())>4:continue
    assert T==2*D or T==6*D
    assert (p-1)%D==0 or (p+1)%D==0
    vals={xs[(2+6*j)%T] for j in range(D)}
    assert len(vals)==D
    # Verify p^2 divides det(Q^(6D)-I) by computing L_(6D)-2 mod p^2.
    a,b=fibmod(6*D,p*p)
    assert (2*b-a-2)%(p*p)==0
    rows['eligible periods']+=1; rows['orbit points']+=D
    groups[(len(f),max(f.values()))]+=1
print(dict(rows)); print('support size, max exponent, primes:', sorted(groups.items()))
