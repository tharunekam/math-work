#!/usr/bin/env python3
"""Cross-check fixed-slope interval splitting, sieve congruences, and integer scale bounds."""
import argparse
import hashlib
import json
import math
import random
import subprocess
from collections import Counter
from pathlib import Path

from sympy import divisors, factorint, primerange

import complete_directions_v3 as v3
import fixed_slope_v1 as v1
import small_slopes_mitm as mitm


def check_divisors(k,binary,rng,stats):
    Q=math.lcm(*range(1,k+1))//k
    primes=list(factorint(Q).items())
    if k<=25:
        ds=list(map(int,divisors(Q*Q)))
        points=[(1,1),(1,Q),(2,Q*Q),(max(1,Q//10),Q*5)]
        expected=[{d for d in ds if a<=d<=b} for a,b in points]
    else:
        near=[math.prod(p**rng.randrange(2*e+1) for p,e in primes) for _ in range(8)]
        points=[(max(1,m-289),m+1051) for m in near if m+1051<2**128]
        points+=[(2**126-200,2**126+1000)]
        expected=[{w for w in range(a,b+1) if Q*Q%w==0} for a,b in points]
    inp=[f'{len(primes)} {len(points)}']+[f'{p} {2*e}' for p,e in primes]+[f'{a} {b}' for a,b in points]
    lines=subprocess.run([binary],input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
    actual=[[] for _ in points]
    for line in lines[1:]:
        i,d=map(int,line.split())
        actual[i].append(d)
    for e,a in zip(expected,actual):
        assert sorted(e)==sorted(a)
    stats['divisor_windows']+=len(points)
    stats['verified_divisors']+=sum(map(len,expected))


def check_scales(k,rng,stats):
    data=v3.centered_data(k)
    step,h,offsets,t_num=data
    for _ in range(100):
        n=rng.randrange(0,10**8)
        m=n+rng.randrange(1,10**8)
        x=step*(n+1)+h
        y=step*(m+1)+h
        d=math.gcd(x,y)
        q,p=x//d,y//d
        fx=math.prod(x+j for j in offsets)
        fy=math.prod(y+j for j in offsets)
        possible=mitm.rational_scales(k,p,q,1,fy*q**k,p**k,fx,data)
        assert d in possible
        stats['exact_positive_scale_controls']+=1


def check_filter(k,stats):
    data=v3.centered_data(k)
    step,h,offsets,_=data
    p,q=5,3
    D=398
    dmin=max(v3.ceil_div(h+1,q),v3.ceil_div(step*k,p-q))
    expected=set()
    primes=sorted(primerange(k+1,5*k),key=lambda s:abs(s-2*k))[:24]
    for d in range(dmin,D+1):
        if step==2 and d%2==0:
            continue
        n,m=(d*q-h)//step-1,(d*p-h)//step-1
        left,right=math.lcm(*range(n+1,n+k+1)),math.lcm(*range(m+1,m+k+1))
        divtests={s:(left%s==0,right%s==0) for s in primes}
        if all(u==v for u,v in divtests.values()):
            expected.add(d)
        for s,member in v1.prime_filters(k):
            assert (member[p*d%s],member[q*d%s])==(divtests[s][1],divtests[s][0])
        stats['original_interval_sieve_checks']+=1
    seen=set()
    original=v1.validate
    try:
        v1.validate=lambda k,p,q,d,step,h:seen.add(d)
        assert not mitm.verify_early(k,p,q,dmin,D,data,Counter())
    finally:
        v1.validate=original
    assert expected==seen


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--binary',type=Path,required=True)
    args=ap.parse_args()
    stats=Counter()
    rng=random.Random(67720261204)
    for k in (5,9,15,23,25,35,55,75,89,97,100):
        check_divisors(k,args.binary,rng,stats)
    for k in (3,5,6,9,16,23,30,51,76,89,100):
        check_scales(k,rng,stats)
        check_filter(k,stats)
    files=[Path(__file__),Path(v1.__file__),Path(v3.__file__),Path(mitm.__file__),Path(__file__).parent/'interval_divisors.cpp',args.binary]
    print(json.dumps(dict(all_passed=True,counts=dict(stats),source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}),indent=2))

if __name__=='__main__':
    main()
