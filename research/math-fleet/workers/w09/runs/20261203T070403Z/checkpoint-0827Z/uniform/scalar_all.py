"""Exact interval certificates for the finite one-high-plus-b-low sign comparisons."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import json
from pathlib import Path

@lru_cache(None)
def cum_weights(b):
    w=[comb(b,j) for j in range(b+1)]
    A=[0]*(b+2); B=[0]*(b+2)
    for j in reversed(range(b+1)):
        A[j]=A[j+1]+w[j]
        B[j]=B[j+1]+j*w[j]
    return A,B

def rhs(b,d,k,p):
    a,c=p.numerator,p.denominator; A,B=cum_weights(b)
    val=0
    for sign in (-1,1):
        const=(sign-k)*c+(d-sign-b)*a
        start=max(0,min(b+1,(-const)//(2*a)+1))
        val+=const*A[start]+2*a*B[start]
    return F(val,c*2**(b+1))

def lhs(d,k,p):
    a,c=p.numerator,p.denominator
    if k>=d:return F()
    val=(d*a-k*c)*c**(d-1)
    for j in range(k):
        val+=(k-j)*comb(d,j)*a**j*(c-a)**(d-j)
    return F(val,c**d)

def slope(d,k,p):
    a,c=p.numerator,p.denominator
    if k>=d:return F()
    tail=sum(comb(d-1,j)*a**j*(c-a)**(d-1-j) for j in range(k))
    return d*(1-F(tail,c**(d-1)))

def certify(b,d,k,lo,hi,depth=0):
    l0,l1=lhs(d,k,lo),lhs(d,k,hi)
    r0,r1=rhs(b,d,k,lo),rhs(b,d,k,hi)
    if l0>=r1:return (1,depth)
    if l0>=r0 and l0+(hi-lo)*slope(d,k,lo)>=r1:return (1,depth)
    if l1>=r1 and l1-(hi-lo)*slope(d,k,hi)>=r0:return (1,depth)
    if depth>18:
        raise ValueError((b,d,k,lo,hi,lhs(d,k,lo)-rhs(b,d,k,lo)))
    mid=(lo+hi)/2
    a,ad=certify(b,d,k,lo,mid,depth+1)
    z,zd=certify(b,d,k,mid,hi,depth+1)
    return a+z,max(ad,zd)

def main():
    out=[]
    for b in range(1,256):
        for d,lo in [(2*b+2,F(1,b+2)),(2*b+1,F(2,2*b+3))]:
            hi=min(F(1,2),F(1,b))
            if lo>hi:continue
            calls=[certify(b,d,k,lo,hi) for k in range(1,5)]
            out.append(dict(b=b,d=d,lo=str(lo),hi=str(hi),interval_counts=[x[0] for x in calls],max_depth=max(x[1] for x in calls)))
    print(json.dumps(dict(block_families=len(out),largest_depth=max(e['max_depth'] for e in out),total_certified_intervals=sum(sum(e['interval_counts']) for e in out),rows=out),indent=2))
if __name__=='__main__':main()
