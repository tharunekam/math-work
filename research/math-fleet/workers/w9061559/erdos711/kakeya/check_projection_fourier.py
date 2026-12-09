#!/usr/bin/env python3
"""Exact finite audit for quotient projection and Fourier Hall certificates.
No floating-point arithmetic is used. This is not a Lean/stock checker.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
import json
import random
import sys

@lru_cache(None)
def factor(n):
    a=[]
    p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0: n//=p; e+=1
            a.append((p,e))
        p=3 if p==2 else p+2
    if n>1: a.append((n,1))
    return tuple(a)

@lru_cache(None)
def divisors(n):
    out=[1]
    for p,e in factor(n): out=[d*p**j for d in out for j in range(e+1)]
    return tuple(sorted(out))

@lru_cache(None)
def phi(n):
    return prod((p-1)*p**(e-1) for p,e in factor(n))

@lru_cache(None)
def mobius_support(n):
    out=[(1,1)]
    for p,_ in factor(n): out += [(d*p,-s) for d,s in out]
    return tuple(out)

def unit_prefix(t,a):
    return sum(s*(a//d) for d,s in mobius_support(t))

@lru_cache(None)
def central_index(t):
    if t==2: return 1
    if t%2: return (t-1)//2
    if t%4==0: return t//2-1
    return t//2-2

@lru_cache(None)
def central_cutoff(m):
    return min((m//t)*central_index(t) for t in divisors(m) if t>1)

@lru_cache(None)
def pair_min(m,ell):
    u=phi(m)
    return min(u-2*(u//phi(t))*unit_prefix(t,(ell*t-1)//m) for t in divisors(m) if t>1)

@lru_cache(None)
def loss(m,q):
    """Sum only over partially retained prime powers (not omitted primes)."""
    return sum((Fraction(1,p**(e+1)) for p,e in factor(q) if m%(p**(e+1))==0),Fraction(0))

@lru_cache(None)
def best_ratio(m,ell):
    u=phi(m)
    opts=[(Fraction(u,phi(q))*(1-loss(m,q))/((ell+q-1)//q),q) for q in divisors(m) if q<m]
    return max(opts)

def fourier_constant(m,ell):
    if 4*ell<=m: return 2
    if 3*ell<=m: return 4
    return 24

def sufficient(m,ell):
    if ell<=1: return True,'one_hole',1
    if 2*phi(m)>=m-1: return True,'strata',1
    emin=pair_min(m,ell)
    h0=emin+2
    if h0>ell: return True,'pair_only',1
    ratio,q=best_ratio(m,ell)
    # h^2(A-1)+h >= C M implies E+C_B >= h-1.
    # The left side is increasing for h>=h0 when A>1.
    if ratio>1 and (ratio-1)*h0*h0+h0>=fourier_constant(m,ell)*m:
        return True,'projection_fourier',q
    return False,'unresolved',q

@lru_cache(None)
def units(m): return tuple(d for d in range(1,m) if gcd(d,m)==1)

@lru_cache(None)
def inverse_units(m): return tuple((d,pow(d,-1,m)) for d in units(m))

def fits_arc(vals,m,ell):
    r=sorted(set(vals))
    if not r: return True
    gaps=[b-a for a,b in zip(r,r[1:])]+[r[0]+m-r[-1]]
    return m-max(gaps)+1<=ell


def audit_support(m,B,ell,counts,all_quotients=True):
    h=len(B)
    assert 0<h<=ell
    assert fits_arc(B,m,ell)
    u=phi(m)
    eligible=sum(fits_arc((b*inv%m for b in B),m,ell) for _,inv in inverse_units(m))
    C=fourier_constant(m,ell)
    assert eligible*h<=C*m
    counts['exact_eligible_unit_bounds']+=1
    excluded=u-eligible
    if h>=2:
        assert excluded>=pair_min(m,ell)
        counts['pair_min_checks']+=1
    ds=divisors(m)
    surj={g for g in ds if len({b%g for b in B})==g}
    assert 1 in surj
    for g in surj:
        assert all(a in surj for a in divisors(g))
    counts['downset_checks']+=1
    proper=sum(phi(m//g) for g in surj if 1<g<m)
    qs=[q for q in ds if q<m] if all_quotients else [1,best_ratio(m,ell)[1]]
    for q in qs:
        U=len({b%q for b in B})
        W=sum(phi(q//g) for g in divisors(q) if g in surj)
        assert U<=W
        assert h<=((ell+q-1)//q)*U
        counts['quotient_shattering_checks']+=1
        counts['interval_envelope_checks']+=1
        for p,e in factor(q):
            if m%(p**(e+1))==0:
                mass=sum(phi(q//g) for g in divisors(q) if g in surj and g%(p**e)==0)
                assert mass*p**e<=W
                counts['partial_prime_power_checks']+=1
        weighted=sum(phi(m//g) for g in divisors(q) if g in surj)
        expected=Fraction(u,phi(q))*(1-loss(m,q))*W
        assert weighted>=expected
        assert proper+u>=weighted
        A=Fraction(u,phi(q))*(1-loss(m,q))/((ell+q-1)//q)
        assert proper+excluded>=A*h-Fraction(C*m,h)
        counts['weighted_projection_checks']+=1
        counts['combined_exclusion_checks']+=1
    ok,_,_=sufficient(m,ell)
    if ok:
        assert proper+excluded>=h-1
        counts['certified_hall_checks']+=1
    return proper+excluded


def main(limit):
    counts=Counter()
    rng=random.Random(71120261208)
    for m in range(3,32):
        ell=central_cutoff(m)
        for mask in range(1<<(ell-1)):
            B=[0]+[i+1 for i in range(ell-1) if mask>>i&1]
            audit_support(m,B,ell,counts)
            counts['exhaustive_supports']+=1
    for m in [*range(32,161),180,210,225,315,360,420,945,1050,1155,3003]:
        ell=central_cutoff(m)
        for _ in range(12):
            size=rng.randint(1,ell)
            B=sorted(rng.sample(range(ell),size))
            audit_support(m,B,ell,counts,all_quotients=m<=420)
            counts['sampled_supports']+=1
    # Check arbitrary quotient supports independently of the interval constraint.
    for q in range(1,13):
        for mask in range(1<<q):
            B=[b for b in range(q) if mask>>b&1]
            W=sum(phi(q//g) for g in divisors(q) if len({b%g for b in B})==g)
            assert len(B)<=W
            counts['all_quotient_supports']+=1
    # Independent small exact controls for central-unit cutoff, prefix count and pair mask.
    for m in range(3,121):
        ell=central_cutoff(m)
        assert ell==min((m//t)*max(min(j,t-j) for j in units(t)) for t in divisors(m) if t>1)
        counts['central_cutoff_checks']+=1
        for delta in range(1,m):
            t=m//gcd(m,delta)
            a=(ell*t-1)//m
            pcount=sum(gcd(j,t)==1 for j in range(1,a+1))
            assert pcount==unit_prefix(t,a)
            excluded=sum(min(delta*inv%m,-delta*inv%m)>=ell for _,inv in inverse_units(m))
            assert excluded==phi(m)-2*(phi(m)//phi(t))*pcount
            counts['exact_pair_mask_checks']+=1
    classifications=Counter()
    unresolved=[]
    new_examples=[]
    for m in range(3,limit+1,2):
        ell=central_cutoff(m)
        assert 2*ell==m-m//factor(m)[0][0]
        ok,kind,q=sufficient(m,ell)
        classifications[kind]+=1
        if not ok: unresolved.append(m)
        if m>3003 and kind=='projection_fourier' and len(new_examples)<10:
            ratio,_=best_ratio(m,ell)
            new_examples.append({'M':m,'K':m-ell,'q':q,'ratio':str(ratio),'pair_min':pair_min(m,ell)})
        if m>3003 and ok and 2*phi(m)<m-1: counts['new_low_totient_odd_certificates']+=1
    # Negative control: below the sharp odd cutoff, holes 0,M/p allow all directions.
    for m in range(3,152,2):
        ell=central_cutoff(m)+1
        p=factor(m)[0][0]; B=[0,m//p]
        assert all(fits_arc((b*inv%m for b in B),m,ell) for _,inv in inverse_units(m))
        assert all(len({b%g for b in B})<g for g in divisors(m) if 1<g<m)
        counts['sharp_lower_controls']+=1
    return {'scope':'exact finite integer audit; not Lean/stock; analytic eventual result proved separately',
            'odd_limit':limit,'counts':dict(sorted(counts.items())),
            'classifications':dict(sorted(classifications.items())),
            'unresolved_by_this_certificate':unresolved,
            'new_examples':new_examples,'failures':0}

if __name__=='__main__':
    print(json.dumps(main(int(sys.argv[1]) if len(sys.argv)>1 else 100000),sort_keys=True,indent=2))
