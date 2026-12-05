"""Bound the total chain charge in each mandatory eleven-prime profile."""
from bisect import bisect_right
from functools import lru_cache
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import argparse
import json
from prime_profile_charges import BASE, EXTRAS, INPUT, bound
from check_terminal_bounds import read_pairs, powers_through, capacities
from replay_terminal_openssl import FermatBaseTwo
from terminal_reachability import common_multiple, primes_through


def coefficients(cap, usable):
    squarefree = [1]
    for p in sorted(usable):
        squarefree.extend([x*p for x in squarefree if x*p<=cap//2])
    result = []
    for odd in squarefree:
        w = odd
        while 2*w<=cap:
            c=2*w
            while c<=cap:
                result.append(c)
                c*=2
            w*=53
    return sorted(result)


def small_catalogue(cap,core,spent,cutoff):
    known=set(core)
    low=2
    while low<=cap:
        high=min(cap,2*low-1)
        for c in coefficients(high+1,known-spent):
            p=c-1
            if p<low or p in known or p==53 or p<=cutoff or p%3!=1:continue
            if pow(2,p-1,p)==1 and pow(3,p-1,p)==1:known.add(p)
        low*=2
    return coefficients(2*cap,known-spent)


def validate_retained(pairs, known3, bits):
    # The caller verifies that every retained base-three prime test is repeated
    # before the final result. This optional input is only a local timing cache.
    if known3 is None:return []
    kept={tuple(map(int,l.split())) for l in known3.read_text().splitlines()}
    return [(u,v,53**v<<u) for u,v in pairs if (u,v) in kept and (53**v<<u)<=1<<bits]


def profile(rows, core, bits, radius, expo, F):
    M=1<<bits
    spent={5}|{p for p in core if any((q+1)%p==0 for q in core)}
    w=prod(Fraction(p+1,p) for p in core)
    cutoff=w/(2-w)
    cap=1<<radius
    cs=small_catalogue(cap//2,core,spent,cutoff)
    trial=prod(primes_through(1600))
    @lru_cache(None)
    def reaches(x):
        if x%4==1 and ((x%524288==1 and pow(53,262144,x)==x-1) or
                        pow(2,gcd(x-1,expo),x)==1):return True
        for i in range(bisect_right(cs,M//x)):
            c=cs[i];y=c*x-1
            if y%3!=1 or gcd(y,trial)!=1:continue
            if F.test(y) and reaches(y):return True
        return False
    caps=bound(rows,bits,core)
    removed=[(u,v,c) for u,v,t,c in caps if t>M//cap and not reaches(t)]
    # The charge on vertices already in the core is exact. Its upward paths
    # can continue beyond the core only once for each of its unspent roots.
    terminal_core=sum(c for _,_,t,c in caps if t in core)
    def ord53(z):
        v=0
        while z%53==0:z//=53;v+=1
        return v
    powers=powers_through(53,M)
    core_upper=sum(ord53(t+1) for t in core)+sum(max(0,bisect_right(powers,(M-2)//(2*(t-1)))-1)
                                                for t in core-spent)
    before=sum(c for _,_,_,c in caps)
    after=before-terminal_core+core_upper-sum(item[2] for item in removed)
    return {'extra':sorted(core-BASE),'spent':sorted(spent),'possible_coefficients':len(cs),
            'removed':removed,'initial_capacity':before,'core_terminal_capacity':terminal_core,
            'core_component_capacity':core_upper,'remaining':after,'nodes':reaches.cache_info().misses}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pairs',type=Path);ap.add_argument('bits',type=int);ap.add_argument('radius',type=int)
    ap.add_argument('--cached-base-three',type=Path);ap.add_argument('--profile',type=int, choices=range(4))
    a=ap.parse_args();pairs,summary,digest=read_pairs(a.pairs)
    if digest!=INPUT or not 2048<=a.bits<=3000 or not 8<=a.radius<=56:raise ValueError('unsupported input')
    powers=powers_through(53,1<<a.bits)
    A=capacities(1<<a.bits,[(u,v) for u,v in pairs if v<len(powers)],powers)['binary_exponent_upper_bound']
    expo=common_multiple(A//2)
    if a.cached_base_three is not None:
        rows=[(u,v,x-1) for u,v,x in validate_retained(pairs,a.cached_base_three,a.bits)]
    else:
        from prime_profile_charges import candidates
        rows=candidates(a.pairs,a.bits)
    F=FermatBaseTwo()
    try:
        for i,extra in enumerate(EXTRAS):
            if a.profile is not None and i!=a.profile: continue
            out=profile(rows,BASE|set(extra),a.bits,a.radius,expo,F)
            print(json.dumps({'bits':a.bits,'radius':a.radius,'input':digest,'binary_bound':A,**out}),flush=True)
    finally:F.close()
