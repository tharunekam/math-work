"""Exact finite controls for the translated-box rank-two argument.
No finite test is used as the asymptotic proof.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, prod
from functools import reduce
import json
from sympy import factorint

CASES = [(2,3,8,8),(2,3,8,16),(2,3,16,8),(2,5,8,10),(4,7,8,8),
         (7,13,8,8),(2,9,8,8),(3,4,10,8),(11,2,8,12),(2,11,12,8),
         (2,3,8,24),(2,3,24,8)]

def run(q,r,M,N):
    # Distinctness verified directly in this finite control.
    W=[q**i*r**j for i in range(1,M+1) for j in range(1,N+1)]
    assert len(W)==len(set(W))
    H=[Fraction(w+1,w-1) for w in W]
    D=lcm(*(h.denominator for h in H))
    raw=[int(h*D) for h in H]
    G=reduce(gcd,raw)
    A=[a//G for a in raw]
    assert reduce(gcd,A)==1 and len(set(A))==M*N
    d,e=M//2,N//2
    net=Counter(); count=0
    for s in range(M,3*M//2+1):
        for t in range(N,3*N//2+1):
            U=q**s*r**t-1; V=q**(s-d)*r**(t-e)-1
            assert U>q**d*r**e*V>0
            net.update({int(p):int(v) for p,v in factorint(U).items()})
            net.subtract({int(p):int(v) for p,v in factorint(V).items()})
            count+=1
    positives={p:v for p,v in net.items() if v>0}
    for p in positives:
        if p==2: continue
        # A separate check of prime survival on actual primitive vertices,
        # not the p-adic decomposition used in the written argument.
        seen={}
        for i,a in enumerate(A):
            residue=a%p
            if (-residue)%p in seen:
                j=seen[(-residue)%p]
                assert i!=j and (A[i]+A[j])%p==0
                break
            seen[residue]=i
        else: raise AssertionError((q,r,M,N,p))
    return dict(q=q,r=r,M=M,N=N,vertices=len(A),box_count=count,
                positive_prime_count=len(positives),odd_positive_prime_count=sum(p!=2 for p in positives),
                all_odd_positive_primes_survive=True,
                primitive_max_bits=max(A).bit_length())

if __name__=='__main__':
    rows=[run(*case) for case in CASES]
    print(json.dumps(dict(scope='Finite exact controls only; no root solution',rows=rows),indent=2))
