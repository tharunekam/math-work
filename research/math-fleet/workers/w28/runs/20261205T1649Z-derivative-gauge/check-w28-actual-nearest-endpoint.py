"""Exact finite reduced-defect, cylinder-conversion and sieve checks."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def squarefree_labels(limit):
    phi = list(range(limit+1))
    good = [True]*(limit+1)
    biggest = [1]*(limit+1)
    for p in range(2, limit+1):
        if phi[p] != p:
            continue
        for j in range(p, limit+1, p):
            phi[j] -= phi[j]//p
            biggest[j] = p
        for j in range(p*p, limit+1, p*p):
            good[j] = False
    return [(i, phi[i], biggest[i]) for i in range(2, limit+1) if good[i]], phi


def check():
    labels, phis = squarefree_labels(60000)
    stats = Counter()
    for aa, bb in ((3,4),(5,8),(2,3),(7,10),(11,15),(37,53),(5,11)):
        seen = set()
        for a, phi, largest in labels:
            e = bb*phi-aa*a
            if e <= 0:
                continue
            g = gcd(a,phi)
            c,d,k = phi//g,a//g,e//g
            n = bb*c//k+1
            if n <= max(aa,bb,largest):
                continue
            f = n*k-bb*c
            assert 1 <= f <= k and aa*d == (n-1)*k-f
            assert gcd(d,phis[d])==1
            assert (k,f,n) not in seen
            seen.add((k,f,n))
            h = gcd(k,f)
            assert aa*bb%h==0 and h==gcd(bb*c,aa*d)
            u,v,B,D = k//h,f//h,bb*c//h,aa*d//h
            assert gcd(n,B)==gcd(v,B) and gcd(n,D)==gcd(u+v,D)
            pretested = gcd(v,B)==gcd(u+v,D)==1
            if prime(n):
                assert pretested
                assert n>largest
                stats["prime"]+=1
            elif pretested:
                stats["composite_passing_both_gcds"]+=1
            else:
                stats["composite_caught_by_gcds"]+=1
            true_or_candidate = F(phi*(n-1),a*n)
            gap = true_or_candidate-F(aa,bb)
            assert 1/(a*n*gap)==F(bb,g*f)
            # The raw cylinder conversion cancels the common cutoff product.
            H=2**max(0,(gap.denominator//gap.numerator).bit_length()-1)
            t=H*gap
            assert F(H,n)*F(1,phi)*F(phi,a)/t==F(bb,g*f)
            stats["candidates"]+=1
    assert stats["prime"] and stats["composite_passing_both_gcds"] and stats["composite_caught_by_gcds"]
    fermat=(5,17,257,65537)
    for j in range(1,5):
        A,phia=prod(fermat[:j]),prod(p-1 for p in fermat[:j])
        assert 4*phia-3*A==1
        nearest=4*phia+1
        if j==4:
            assert nearest==641*6700417 and gcd(nearest,A*phia)==1
        else:
            assert nearest==fermat[j]
    stats["fermat_chain_edges"]=len(fermat)
    return stats


print(json.dumps(check(),sort_keys=True))
