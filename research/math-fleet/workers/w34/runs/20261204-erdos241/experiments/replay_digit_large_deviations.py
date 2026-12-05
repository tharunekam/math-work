"""Exact replay for the finite carry, energy and Riesz-product ingredients."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json


def b3(A):
    triples = [sum(t) for t in combinations_with_replacement(A,3)]
    return len(triples) == len(set(triples))


def window_check(A,N,q,j,b):
    L,B=q**j,q**b
    coords=[(a//L)%B for a in A]
    pairs=Counter((x+y)%B for x in coords for y in coords)
    window_energy=sum(v*v for v in pairs.values())
    full=Counter(x+y for x in A for y in A)
    R4=Counter()
    for x,u in full.items():
        for y,v in full.items():
            R4[x-y]+=u*v
    possible=[t for t in range(-2*N,2*N+1)
              if min(t%(L*B),(-t)%(L*B))<=2*(L-1)]
    assert R4[0]==2*len(A)**2-len(A)
    assert all(R4[t]<=4*len(A) for t in R4 if t)
    assert window_energy<=sum(R4[t] for t in possible)
    assert window_energy<=R4[0]+4*len(A)*(len(possible)-1)
    # Exact ceiling-free product bound from the covering intervals.
    assert len(possible)*L*B <= (L*B+4*N+4*L)*(4*L+1)


N=16
sets=windows=0
for m in range(1,6):
    for A in combinations(range(1,N+1),m):
        if not b3(A):
            continue
        sets+=1
        for q in (2,3,5):
            n=0
            while q**n<=N:
                n+=1
            for j in range(n):
                for b in range(1,n-j+1):
                    window_check(A,N,q,j,b)
                    windows+=1
patterns=0
for q,g,l in [(2,2,8),(3,2,7),(5,1,6)]:
    B=q**(g*l+3)
    coeff={}
    exact_sum=Fraction(0)
    for h in product((-1,0,1),repeat=l):
        f=sum(x*q**(g*i) for i,x in enumerate(h))%B
        assert f not in coeff
        weight=sum(x!=0 for x in h)
        coeff[f]=Fraction(1,8)**weight
        exact_sum+=Fraction(1,16)**weight
    assert exact_sum==Fraction(9,8)**l
    patterns+=len(coeff)
print(json.dumps({"b3_sets":sets,"digit_windows":windows,
                  "distinct_riesz_coefficients":patterns},sort_keys=True))
