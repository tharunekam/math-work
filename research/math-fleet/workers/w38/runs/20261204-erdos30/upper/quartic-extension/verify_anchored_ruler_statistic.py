from math import isqrt
from fractions import Fraction as Q
from bisect import bisect_left,bisect_right
import json

def primes_dividing(v):
    factors=set(); q=2
    while q*q<=v:
        while v%q==0:
            factors.add(q);v//=q
        q+=1
    if v>1:factors.add(v)
    return factors

def ruzsa(p):
    factors=primes_dividing(p-1)
    gen=next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in factors))
    mod=p*(p-1)
    A=sorted(i+(p-1)*((i-pow(gen,i,p))%p) for i in range(p-1))
    gaps=[((A[(j+1)%len(A)]-A[j])%mod,j) for j in range(len(A))]
    gap,j=max(gaps)
    shift=A[(j+1)%len(A)]
    return sorted((a-shift)%mod for a in A)

def evaluate(A,h):
    k=len(A)
    R=[bisect_left(A,a+h)-i-1 for i,a in enumerate(A)]
    L=[i-bisect_right(A,a-h) for i,a in enumerate(A)]
    E=sum(R);short=sum(u*(u-1)//2 for u in R)
    cross=sum(x*y for x,y in zip(R,L))-short
    en=sum((x-y)**2 for x,y in zip(R,L))
    W=sum(u*(u+1)//2 for u in R)
    assert en==2*E+2*short-2*cross
    assert en>=Q(12*W*W,k*(k*k-1)) and E<=h-1
    return dict(k=k,n=A[-1]+1,h=h,occupied=E,missing=h-1-E,anchored_divergence_energy=en,
                energy_over_h=str(Q(en,h)),rank_lower_over_h=str(Q(12*W*W,k*(k*k-1)*h)))

rows=[]
for p in [17,31,61,127,251,509,1021]:
    A=ruzsa(p);k=len(A);h=isqrt(k**3)
    rows.append(evaluate(A,h))
print(json.dumps(rows,indent=2))
