"""Optimistic one-stage integer Elias windows for a proposed linear height profile."""
from fractions import Fraction
from math import comb

def ball(n,h):
    return sum(comb(n,z) for z in range(max(0,h+1)))

def bounds(s,num=3,den=11,discard=2,actual_h=None):
    h=num*s//den if actual_h is None else actual_h
    if h<3:return
    m=s-discard
    residual=sum(ball(s,h-1-b) for b in range(3))
    best=None
    for d in range(2,h):
        counts=[1]
        for j in range(discard+1,s+1):
            height=num*j//den
            cap=len(counts) if height>=d else min(len(counts),height)
            counts=[(counts[k] if k<len(counts) else 0)+(counts[k-1] if k else 0) for k in range(cap+1)]
        for r,F in enumerate(counts):
            if not F or r<=d:continue
            div=r*r-m*(r-d-1)
            if div<=0:continue
            L=m*(d+1)//div
            price=Fraction(4*L*residual,F)
            if best is None or price<best[0]:best=(price,d,r,L,F)
    return h,best

if __name__=='__main__':
    import sys
    for v in sys.argv[1:]:
        h,b= bounds(int(v)); print(v,h,None if not b else (float(b[0]),*b[1:4]),flush=True)
