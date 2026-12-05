"""Replay the core-restricted supplier certificate using a priority queue and bounded discrete logs."""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json

from verify_terminal_reachability import can_be_binary_root

def coefficients(cap, core=None, spent=None, prime_test=None):
    """Generate possible even multipliers in increasing order after each new factor is found."""
    if core is None:
        core = {3,5,7,13,127,211,421}
    if spent is None:
        spent = {3,5,7,211}
    if prime_test is None:
        prime_test = probable
    freely_available=sorted(core-spent)
    product=prod(Fraction(p+1,p) for p in core)
    available=set()
    for mask in range(1<<len(freely_available)):
        odd=prod(p for i,p in enumerate(freely_available) if (mask>>i)&1)
        while odd<=cap//2:
            x=2*odd
            while x<=cap:
                available.add(x)
                x*=2
            odd*=53
    heap=list(available)
    heapify(heap)
    visited=[]
    while heap:
        x=heappop(heap)
        visited.append(x)
        p=x-1
        if p>cap//2 or p<=53 or p in core or p%3!=1 or p%5==4: continue
        if product*(p+1)>=2*p: continue
        if not prime_test(p): continue
        limit=cap//p
        if limit<=x:
            xs=visited[:bisect_right(visited,limit)]
        else:
            xs=[k for k in available if k<=limit]
        for k in xs:
            y=k*p
            if y not in available:
                available.add(y)
                heappush(heap,y)
    return visited

def probable(x):
    if x in (2,3,5,7): return True
    if x<2 or x%2==0: return False
    d=x-1
    while d%2==0: d//=2
    for a in (2,3):
        r=pow(a,d,x)
        if r in (1,x-1): continue
        s=d
        while s<x-1 and r!=x-1:
            r=r*r%x
            s*=2
        if r!=x-1: return False
    return True

def verify(pair_file,cert):
    raw=pair_file.read_bytes()
    proof=json.loads(cert.read_bytes())
    assert sha256(raw).hexdigest()==proof['input_sha256']
    lines=raw.decode().splitlines()
    envelope=json.loads(lines.pop())
    assert envelope['bits']==2048 and envelope['full_capacity']<524288
    rows=[tuple(map(int,l.split())) for l in lines]
    M=2**proof['bits']
    cap=2**proof['radius']
    factors=coefficients(cap)
    assert factors==sorted(set(factors))
    A=sum(2047-((2**u*53**v-2).bit_length()-1)+u for u,v in rows)
    assert A==proof['binary_bound']
    trial=prod(i for i in range(2,900) if all(i%j for j in range(2,isqrt(i)+1)))
    @lru_cache(maxsize=None)
    def root(x):
        if pow(53,262144,x)==x-1 or can_be_binary_root(x,A): return True
        assert x>900 and x%3==1
        for k in factors[:bisect_right(factors,M//x)]:
            if k%3!=2 or (k*x)%5==0: continue
            y=k*x-1
            if gcd(y,trial)==1 and probable(y) and root(y): return True
        return False
    def extra(t):
        d=0
        available=(M-2)//(2*(t-1))
        while available>=53:
            available//=53
            d+=1
        return d
    claims={(u,v):value for u,v,value in proof['unreachable']}
    assert len(claims)==len(proof['unreachable'])
    counted=set()
    before=after=survivors=0
    for u,v in rows:
        t=2**u*53**v-1
        if t+1>M or (t!=3 and pow(3,t-1,t)!=1): continue
        survivors+=1
        if t==3: continue
        value=v+extra(t)
        before+=value
        if (u,v) in claims:
            assert t>M//cap and claims[u,v]==value and not root(t)
            counted.add((u,v))
        else:
            after+=value
    assert counted==set(claims)
    assert (survivors,before,after)==(proof['candidates'],proof['before'],proof['after'])
    assert after<262144
    return dict(certificate_sha256=sha256(cert.read_bytes()).hexdigest(),bits=proof['bits'],
                upward_supplier_searches=root.cache_info().misses,checked_terminals=len(counted),
                heap_coefficients=len(factors),capacity_before=before,capacity_after=after)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pairs',type=Path)
    ap.add_argument('certificate',type=Path)
    args=ap.parse_args()
    print(json.dumps(verify(args.pairs,args.certificate),indent=2))
