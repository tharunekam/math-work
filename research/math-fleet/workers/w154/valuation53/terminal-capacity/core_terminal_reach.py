"""Use the mandatory seven-prime core to enumerate possible small factors of suppliers."""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json

from check_terminal_bounds import read_pairs, powers_through
from replay_terminal_openssl import FermatBaseTwo
from terminal_reachability import common_multiple, primes_through

CORE = {3,5,7,13,127,211,421}
# The binary seed supplies 5; 5, 13, and 421 supply 3, 7, and 211.
SPENT = {3,5,7,211}

def multipliers(cap, ordinary):
    """Every admissible even k up to cap belongs to this sorted superset."""
    products = [1]
    for p in sorted(ordinary - SPENT):
        extra = [m*p for m in products if m <= cap//(2*p)]
        products.extend(extra)
    result = set()
    for odd in products:
        z = odd
        while 2*z <= cap:
            y = 2*z
            while y <= cap:
                result.add(y)
                y *= 2
            z *= 53
    return sorted(result)

def possible_small_primes(cap):
    weight=prod(Fraction(p+1,p) for p in CORE)
    cutoff=weight/(2-weight)
    known=set(CORE)
    low=2
    while low<=cap:
        high=min(cap,2*low-1)
        # Every ordinary divisor q of x+1 satisfies q <= (x+1)/2 <= low.
        # The possible equality is the power of two low, which is not odd.
        for even in multipliers(high+1,known):
            x=even-1
            if x<low or x in known or x==53: continue
            if x<=cutoff or x%3!=1 or x%5==4: continue
            if pow(2,x-1,x)==1 and pow(3,x-1,x)==1:
                known.add(x)
        low*=2
    return known

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pairs',type=Path)
    ap.add_argument('--bits',type=int,default=2048)
    ap.add_argument('--radius',type=int,default=36)
    args=ap.parse_args()
    if not (100<=args.bits<=2048 and 1<=args.radius<=44): raise ValueError('unsupported envelope')
    rows,summary,digest=read_pairs(args.pairs)
    assert summary['bits']==2048 and summary['ordinary_capacity']<524288
    M=2**args.bits
    powers=powers_through(53,2**2048)
    A=sum(2047-(((powers[v]<<u)-2).bit_length()-1)+u for u,v in rows)
    exponent_multiple=common_multiple(A//2)
    rcap=2**args.radius
    small=possible_small_primes(rcap//2)
    factors=multipliers(rcap,small)
    print(json.dumps({'possible_small_primes':len(small),'candidate_multipliers':len(factors)}),file=__import__('sys').stderr,flush=True)
    trial=prod(primes_through(2000))
    F=FermatBaseTwo()
    stats=dict(nodes=0, modular_tests=0, possible_seed=0)
    @lru_cache(maxsize=None)
    def viable(x):
        stats['nodes']+=1
        if x%4==1:
            if (x%524288==1 and pow(53,262144,x)==x-1) or pow(2,gcd(x-1,exponent_multiple),x)==1:
                stats['possible_seed']+=1
                return True
        for idx in range(bisect_right(factors,M//x)):
            k=factors[idx]
            y=k*x-1
            if y%3!=1 or y%5==4 or gcd(y,trial)!=1: continue
            stats['modular_tests']+=1
            if F.test(y) and viable(y): return True
        return False
    try:
        if not F.lib.BN_set_word(F.base,3): raise RuntimeError('could not set Fermat base')
        targets=[]
        for u,v in rows:
            x=(powers[v]<<u)-1
            if x+1<=M and (x==3 or F.test(x)): targets.append((u,v,x))
        if not F.lib.BN_set_word(F.base,2): raise RuntimeError('could not reset Fermat base')
        charge=lambda t,v:v+max(0,bisect_right(powers,(M-2)//(2*(t-1)))-1)
        initial=sum(charge(t,v) for u,v,t in targets if t!=3)
        removed=[]
        for u,v,t in targets:
            if t> M//rcap and not viable(t): removed.append([u,v,charge(t,v)])
        print(json.dumps(dict(bits=args.bits,radius=args.radius,input_sha256=digest,binary_bound=A,
            core=sorted(CORE),spent=sorted(SPENT),small_candidates=len(small),multipliers=len(factors),
            candidates=len(targets),before=initial,unreachable=removed,
            after=initial-sum(c for _,_,c in removed),statistics=stats),indent=2))
    finally: F.close()

if __name__=='__main__': main()
