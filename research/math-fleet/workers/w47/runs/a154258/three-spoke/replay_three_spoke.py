#!/usr/bin/env python3
"""Independent exact replay: integer roots, matrix powers, trial primality.
Uses SymPy only for the exact integer_nthroot operation; no numerical logs.
"""
from fractions import Fraction as F
from math import prod,isqrt
from itertools import combinations
from functools import lru_cache
from sympy import integer_nthroot

CAP=503; DEN=1000; CUT=1048576; DMAX=CAP**3
# Independently derive minimal D for the rational determinant bound.
thresholds=[]
for a in range(1,335):
    num=13**(6*DEN)*(3*DEN)**(2*a); den=8**(6*DEN)
    C=(num+den-1)//den
    z,exact=integer_nthroot(C,2*a)
    z=max(3*DEN,z+(not exact))
    X=(z+a-1)//a
    D=(1+isqrt(1+4*X))//2
    if D*(D-1)<X:D+=1
    assert D*(D-1)>=X and (D-1)*(D-2)<X
    thresholds.append(min(D,DMAX+1))
assert all(x>=y for x,y in zip(thresholds,thresholds[1:]))
@lru_cache(None)
def B(D):
    lo,hi=0,len(thresholds)-1
    while lo<hi:
        m=(lo+hi)//2
        if thresholds[m]<=D:hi=m
        else:lo=m+1
    assert thresholds[lo]<=D
    return F(lo+1,DEN)

def trial_prime(n):
    if n<2:return False
    return all(n%d for d in range(2,isqrt(n)+1))
small_primes=[p for p in range(2,1025) if trial_prime(p)]
@lru_cache(None)
def prime(n):
    if n<2:return False
    for p in small_primes:
        if p*p>n:return True
        if n%p==0:return n==p
    assert n<=CUT
    return True

def matmul(A,B):
    a,b,c,d=A; e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
@lru_cache(None)
def L(n):
    R=(1,0,0,1); Q=(1,1,1,0)
    while n:
        if n&1:R=matmul(R,Q)
        n//=2; Q=matmul(Q,Q)
    return R[0]+R[3]
fac={7:[29,211],11:[199,9901],13:[79,521,859],17:[919,3469,3571],19:[229,9349,95419],23:[139,461,691,1485571]}
for q,ps in fac.items():
    assert L(3*q)==4*prod(ps) and all(trial_prime(p) for p in ps) and len(ps)==len(set(ps))
def good(q):return 1-(F(len(fac[q]),q) if q in fac else B(q))

counts={}
@lru_cache(None)
def refined(T):
    D=prod(T)
    if len(T)==2:
        q,r=T; num=L(3*q*r)*L(3); den=L(3*q)*L(3*r)
    else:
        q,r,s=T; num=L(3*q*r*s)*L(3*q)*L(3*r)*L(3*s); den=L(3*q*r)*L(3*q*s)*L(3*r*s)*L(3)
    C,rem=divmod(num,den);assert rem==0
    hits=[]
    # Visit arithmetic progressions separately instead of pairing candidates.
    for sign in [-1,1]:
        for p in range(2*D+sign,CUT+1,2*D):
            if prime(p) and C%p==0:
                hits.append(p)
                while C%p==0:C//=p
    # Independently count possible remaining factors by base-2^20 division.
    k=0
    while C>=CUT:
        C//=CUT;k+=1
    counts[T]=len(hits)
    return min(B(D),F(len(hits)+k,D))

def check(T,use_refined):
    q,r,s=T;a,b,c=map(good,T)
    if use_refined:
        x,y,z,w=refined((q,r)),refined((q,s)),refined((r,s)),refined(T)
    else:
        x,y,z,w=B(q*r),B(q*s),B(r*s),B(q*r*s)
    # Compute the conditional union bound directly.
    total=x/(a*b)+y/(a*c)+z/(b*c)+w/(a*b*c)
    return (1-total)*a*b*c
small=[p for p in range(7,CAP) if trial_prime(p)]
all_rows=[]
for tail in range(4):
    all_rows.extend(T+(CAP,)*tail for T in combinations(small,3-tail))
initial=0; min_margin=F(1); hardest=None
for T in sorted(all_rows):
    m=check(T,False)
    if m<=0:
        initial+=1;assert CAP not in T
        m=check(T,True)
    assert m>0,(T,m)
    if m<min_margin:min_margin,hardest=m,T
assert len(all_rows)==129859 and initial==388 and len(counts)==715 and sum(counts.values())==480
assert min_margin==F(1,38000) and hardest==(19,29,41)
print('independent exact replay: PASS')
print('rows:',len(all_rows),'tail:',sum(CAP in T for T in all_rows),'refined:',initial)
print('quotients:',len(counts),'prime factors:',sum(counts.values()),'minimum margin:',min_margin,'at',hardest)
