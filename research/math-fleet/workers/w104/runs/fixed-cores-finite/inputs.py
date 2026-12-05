"""Enumerate all finite residual cases for the selected-root curve bound."""
from functools import cache
from math import gcd
from pathlib import Path
import sys

@cache
def low(n):
    q=1<<n
    def remainder(a,b):
        while a.bit_length()>=b.bit_length(): a ^= b<<(a.bit_length()-b.bit_length())
        return a
    def pgcd(a,b):
        while b: a,b=b,remainder(a,b)
        return a
    for v in range(3,1<<20,2):
        p=q|v
        x=2
        for k in range(1,n+1):
            sq=sum(1<<(2*j) for j in range(x.bit_length()) if (x>>j)&1)
            x=remainder(sq,p)
            if k<=n//2 and pgcd(x^2,p)!=1: break
        else:
            if x==2: return v
    raise RuntimeError(n)

def cutoff(d): return 2*(2*(d-3)**2*(d-5)+8).bit_length()

@cache
def standard(n):
    order=(1<<n)-1
    exps={order-1}
    m=n//2
    if m%2==1:
        for s in range(1,m):
            if gcd(s,n)==2:
                exps.update([2**s+1,2**(2*s)-2**s+1])
    elif m%4==2:
        k=m//2
        exps.add(2**(2*k)+2**k+1)
    return {((d<<j)%order) for d in exps|{pow(v,-1,order) for v in exps} for j in range(n)}

def finite(max_d,skip):
    for d in range(7,max_d+1,2):
        if d%3==0 or d in skip:continue
        for n in range(12,cutoff(d),2):
            if gcd(d,(1<<n)-1)!=1: tag='nonunit'
            elif d in standard(n): tag='standard'
            else: tag='witness'
            yield n,d,tag

if __name__=='__main__':
    rows=list(finite(int(sys.argv[1]),set(map(int,sys.argv[2:]))))
    for n,d,t in rows:
        if t=='witness':print(n,d,low(n))
    print({t:sum(k==t for _,_,k in rows) for t in ['nonunit','standard','witness']},file=sys.stderr)
