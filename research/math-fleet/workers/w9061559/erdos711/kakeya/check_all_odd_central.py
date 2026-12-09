#!/usr/bin/env python3
"""Finite arithmetic certificate for the all-odd central-cutoff theorem.
The analytic tail is in AllOddCyclicMatching.md. No Lean/stock verdict.
Run beside check_projection_fourier.py.
"""
from collections import Counter
from math import gcd, isqrt, prod
import json
from check_projection_fourier import (factor, phi, divisors, central_cutoff,
    pair_min, fourier_constant, best_ratio, sufficient, loss, inverse_units)
from fractions import Fraction


def primes_through(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(2,isqrt(p)+1))]


def special105():
    m=105; ell=35
    assert central_cutoff(m)==ell
    units=inverse_units(m)
    masks=[0]+[sum(1<<i for i,(_,inv) in enumerate(units)
                    if min(delta*inv%m,-delta*inv%m)>=ell)
               for delta in range(1,ell)]
    # Independently construct forward masks as well.
    for delta in range(1,ell):
        fwd=0
        for i,(d,_) in enumerate(units):
            if any(j*d%m==delta for j in range(ell,m-ell+1)):
                fwd|=1<<i
        assert fwd==masks[delta]
    counts=Counter()
    def visit(B,mask,start):
        counts['nodes']+=1
        excluded=mask.bit_count()
        assert excluded>=len(B)-1
        if excluded>=len(B)+ell-start-1:
            counts['pruned']+=1
            return 1<<(ell-start)
        total=1
        for b in range(start,ell):
            nxt=mask
            for a in B: nxt|=masks[b-a]
            total+=visit(B+[b],nxt,b+1)
        return total
    covered=visit([0],0,1)
    assert covered==1<<(ell-1)
    return dict(counts,covered_normalized_supports=covered,independent_pair_masks=ell-1)


def main():
    ps=primes_through(100)
    assert ps[:10]==[3,5,7,11,13,17,19,23,29,31]
    def T(w): return 24*w*w*(2**w+2)**2*(2*w+1)
    # The ratio of consecutive T(w) is <6 for w>=10, whereas the next
    # odd prime is >=2w+3. Exact initial bound plus monotonicity handles all w>=10.
    assert prod(ps[:10])>T(10)
    assert Fraction(11,10)**2*4*Fraction(23,21)<6
    cases=[]; residual=[]; counts=Counter()
    for w in range(3,10):
        for i,p in enumerate(ps):
            if p>=2*w: break
            first=ps[i:i+w]
            assert len(first)==w
            m0=prod(first); u0=prod(r-1 for r in first)
            C=4 if p==3 else 24
            cap=C*p*p*(2**w+2)**2*(2*w+1)//4
            assert 4*cap==C*p*p*(2**w+2)**2*(2*w+1)
            if 2*u0>=m0:
                mode='totient'
            elif m0>=cap:
                mode='analytic_tail'
            else:
                second=min(m0*p,m0//first[-1]*ps[i+w])
                if second>=cap:
                    mode='single_candidate'
                    residual.append((w,p,cap,m0))
                else:
                    mode='finite_interval'
                    residual.append((w,p,cap,None))
            cases.append({'omega':w,'least_prime':p,'minimal_product':m0,
                          'threshold':cap,'mode':mode})
            counts[mode]+=1
    assert residual==[(3,3,6300,None),(4,3,26244,None),
                      (5,3,114444,None),(6,3,509652,None),
                      (7,5,38025000,37182145)]
    limit=max(cap for w,p,cap,single in residual if single is None)
    # Independent exact sieve for smallest prime, omega, phi. It enumerates
    # all integers in the remaining intervals, not merely squarefree products.
    sp=[0]*(limit+1); omega=[0]*(limit+1); tot=list(range(limit+1))
    for p in range(2,limit+1):
        if sp[p]: continue
        for m in range(p,limit+1,p):
            if not sp[m]: sp[m]=p
            omega[m]+=1
            tot[m]-=tot[m]//p
    caps={(w,p):cap for w,p,cap,single in residual if single is None}
    candidates=[]; by_case=Counter()
    for m in range(3,limit+1,2):
        cap=caps.get((omega[m],sp[m]),0)
        if m>=cap or 2*tot[m]>=m-1: continue
        candidates.append(m)
        by_case[f'{omega[m]},{sp[m]}']+=1
        assert tot[m]==phi(m) and omega[m]==len(factor(m)) and sp[m]==factor(m)[0][0]
        counts['sieve_factor_crosschecks']+=1
    for w,p,cap,single in residual:
        if single is not None:
            assert len(factor(single))==w and factor(single)[0][0]==p
            assert single<cap and 2*phi(single)<single-1
            candidates.append(single)
            by_case[f'{w},{p}']+=1
    failed=[]
    for m in candidates:
        p=factor(m)[0][0]; ell=central_cutoff(m)
        q=m//p
        a=Fraction(phi(m),phi(q))*(1-loss(m,q))/((ell+q-1)//q)
        assert a>=2
        counts['one_prime_quotient_ratio_checks']+=1
        ok,mode,q=sufficient(m,ell)
        if not ok: failed.append(m)
        else: counts['finite_projection_fourier_certificates']+=1
    assert failed==[105]
    special=special105()
    return {'scope':'finite exact integer certificates completing the written all-odd proof; not Lean or stock',
            'counts':dict(sorted(counts.items())), 'residual_cases':residual,
            'case_table':cases,'finite_candidates_by_case':dict(sorted(by_case.items())),
            'finite_interval_limit':limit, 'special105':special,
            'unresolved':[], 'failures':0}

if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
