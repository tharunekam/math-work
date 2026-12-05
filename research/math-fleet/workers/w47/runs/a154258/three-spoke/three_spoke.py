#!/usr/bin/env python3
"""Exact certificate for disjoint three-spoke components, B=6, squarefree support.
No floating point, no external dependencies. All finite cases and the infinite tail
are covered using the factorial determinant budget and finite primitive quotients.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
from functools import lru_cache
from bisect import bisect_left
from collections import Counter

CAP=503
DEN=1000
DMAX=CAP**3
CUT=2**20

def sieve(n):
    a=bytearray(b'\1')*(n+1); a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]: a[p*p::p]=b'\0'*((n-p*p)//p+1)
    return a
prime=sieve(CUT)

@lru_cache(None)
def fib(n):
    if n==0:return 0,1
    a,b=fib(n//2); c=a*(2*b-a); d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def lucas(n):
    a,b=fib(n); return 2*b-a

# k_D/D < alpha when [alpha D(D-1)/3]^(2 alpha) >= (13/8)^6.
# For alpha=a/DEN, raise to DEN and clear denominators.
# Thresholds are exact and monotone: for fixed D with base >=1, increasing alpha
# increases the left hand side. For fixed alpha, increasing D does too.
threshold=[]
R=13**(6*DEN); L=8**(6*DEN)
for a in range(1,DEN//3+2):
    rhs=R*(3*DEN)**(2*a)
    def ok(D):
        x=a*D*(D-1)
        return x>=3*DEN and x**(2*a)*L>=rhs
    if not ok(DMAX):
        threshold.append(DMAX+1);continue
    lo,hi=1,DMAX
    while lo<hi:
        mid=(lo+hi)//2
        if ok(mid):hi=mid
        else:lo=mid+1
    assert ok(lo) and (lo==1 or not ok(lo-1))
    threshold.append(lo)
assert all(a>=b for a,b in zip(threshold,threshold[1:]))
neg=[-d for d in threshold]
@lru_cache(None)
def budget(D):
    # D is a lower bound, not necessarily the actual product in the tail bucket.
    a=bisect_left(neg,-D)+1
    assert a<=len(threshold), (D,a)
    return F(a,DEN)

# Complete first-level factorizations, from the recovered nested-nine source.
small={7:[29,211],11:[199,9901],13:[79,521,859],17:[919,3469,3571],19:[229,9349,95419],23:[139,461,691,1485571]}
for q,ps in small.items():
    assert lucas(3*q)==4*prod(ps) and len(ps)==len(set(ps))
    assert all(p>=2 and all(p%d for d in range(2,isqrt(p)+1)) for p in ps)
def singleton(q):
    return F(len(small[q]),q) if q in small else budget(q)

# Exact primitive quotient for a squarefree D: p of exact spoke support D
# divides L_(3D) and none of L_(3d) for d a proper divisor of D.
# The integer quotient therefore contains all such primes, even if it also
# contains other factors. Check integrality at every evaluated finite row.
@lru_cache(None)
def primitive(qs):
    a,b=1,1
    for k in range(len(qs)+1):
        for sub in combinations(qs,k):
            z=lucas(3*prod(sub))
            if (len(qs)-k)%2:b*=z
            else:a*=z
    assert a%b==0
    return a//b

rows={}
@lru_cache(None)
def improved(qs):
    D=prod(qs); C=primitive(qs); count=0; found=[]
    # An eligible odd prime p has p=2jD +/-1. Enumerate all such p <= CUT.
    for j in range(1,(CUT+1)//(2*D)+1):
        for p in (2*j*D-1,2*j*D+1):
            if p<=CUT and prime[p] and C%p==0:
                count+=1; found.append(p)
                while C%p==0:C//=p
    # Each unlisted eligible prime is >2^20 and divides C. Distinctness gives
    # 2^(20k) <= C <2^bit_length(C), so k <= floor((bit_length(C)-1)/20).
    remaining=(C.bit_length()-1)//20
    v=min(budget(D),F(count+remaining,D))
    rows[qs]=(D,tuple(found),C.bit_length(),remaining,v)
    return v

# Given vertex singleton-good densities at least g_i, condition on their
# product. Union bound over the three pair events and one triple event.
# The exact criterion is sum v_ij/(g_i*g_j)+v_123/(g_1*g_2*g_3)<1.
def margin(T, refine=False):
    g=[1-singleton(q) for q in T]
    assert min(g)>0
    v=lambda qs:improved(qs) if refine else budget(prod(qs))
    return prod(g)-sum(v(tuple(T[i] for i in pair))*g[3-sum(pair)] for pair in combinations(range(3),2))-v(T)

P=[q for q in range(7,CAP) if prime[q]]+[CAP]*3
Ts=sorted(set(combinations(P,3)))
initial=[]; final=[]; min_margin=F(1); hardest=None
for T in Ts:
    m=margin(T)
    if m<=0:
        initial.append(T)
        assert CAP not in T, ('unresolved infinite bucket',T)
        m=margin(T,True)
    if m<=0:final.append((T,m))
    if m<min_margin:min_margin,hardest=m,T
assert not final,final
print('finite prime representatives below',CAP,':',len(P)-3)
print('unordered triple bucket rows:',len(Ts),'infinite-tail rows:',sum(CAP in T for T in Ts))
print('factorial-only exclusions:',len(Ts)-len(initial),'primitive-quotient refinements:',len(initial))
print('distinct primitive quotient rows:',len(rows),'small prime factors found:',sum(len(row[1]) for row in rows.values()))
print('all triple rows excluded, minimum margin:',min_margin,'at',hardest)
print('all pairs included by adding a fresh third prime and using zero extra events')
print('exact integer and rational checks: PASS')
