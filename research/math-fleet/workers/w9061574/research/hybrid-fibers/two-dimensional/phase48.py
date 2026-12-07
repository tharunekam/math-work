#!/usr/bin/env python3
"""Exact phase-aware cut on any explicitly supplied period-pool of ordinary primes."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
import json

def prime_factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n%p == 0:
            out.append(p)
            while n%p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out

def sieve(n):
    flags = bytearray(b'\x01')*(n+1)
    flags[0:2] = b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p]=bytes((n-p*p)//p+1)
    return (p for p, ok in enumerate(flags) if ok and p>3)

def order(a,p):
    n = p-1
    for q in prime_factors(n):
        while n%q == 0 and pow(a,n//q,p)==1:
            n //= q
    return n

def signature(p,e):
    d = gcd(e,48)
    A,B=pow(2,e//d,p),pow(3,e//d,p)
    for z in range(1,p):
        g=pow(z,(p-1)//d,p)
        if all(pow(g,d//q,p)!=1 for q in prime_factors(d)):
            break
    table={pow(g,k,p):k for k in range(d)}
    a,b=table[A],table[B]
    assert gcd(gcd(a,b),d)==1
    if d==1:
        return 1,0,0
    a,b=min(((a*n)%d,(b*n)%d) for n in range(1,d) if gcd(n,d)==1)
    return d,a,b

def residual_models(keys):
    s17,s97,s13=(keys[p] for p in (17,97,13))
    assert (s17,s97)==((16,2,7),(48,1,19))
    def value(sig,k,l): return (sig[1]*k+sig[2]*l)%sig[0]
    classes=set()
    representatives=[]
    shifts=[(u,v) for u in range(48) for v in range(48) if (u-v)%12==0]
    for c in range(16):
        for h in range(48):
            if (c,h) in classes:
                continue
            orbit={((c+value(s17,u,v))%16,(h+value(s97,u,v))%48) for u,v in shifts}
            assert len(orbit)==192 and not orbit&classes
            classes.update(orbit)
            for g in range(12):
                pts=[(k,l) for k in range(48) for l in range(48)
                     if (k-l)%3 and (k-l)%4 and value(s17,k,l)!=c
                     and value(s97,k,l)!=h and value(s13,k,l)!=g]
                assert pts
                representatives.append(((c,h,g),pts))
    assert len(classes)==768 and len(representatives)==48
    return representatives

def main():
    args=ArgumentParser()
    args.add_argument("--period",type=int,default=10810800)
    args.add_argument("--limit",type=int,default=4000000)
    args.add_argument("--primes",help="optional JSON array of additional primes")
    args.add_argument("--full-gcd",action="store_true")
    args=args.parse_args()
    T=args.period
    assert T%48==0
    primes={p for p in sieve(args.limit) if pow(2,T,p)==pow(3,T,p)==1}
    if args.primes:
        with open(args.primes) as f:
            extra=json.load(f)
        for p in extra:
            assert isinstance(p,int) and p>3 and prime_factors(p)==[p]
            assert pow(2,T,p)==pow(3,T,p)==1
            primes.add(p)
    if args.full_gcd:
        g=gcd(2**T-1,3**T-1)
        for p in primes:
            while g%p==0:
                g//=p
        assert g==1
    eq={p:lcm(order(2,p),order(3,p)) for p in primes}
    keys={p:signature(p,e) for p,e in eq.items()}
    models=residual_models(keys)
    tail=primes-{5,7,13,17,97}
    qs=[q for q in prime_factors(T) if q>=5]
    masks=[z for n in range(len(qs)+1) for z in combinations(qs,n)]
    weights={}
    for mask in masks:
        by_key={}
        for p in tail:
            e=eq[p]
            w=Fraction(1,e)
            for q in mask:
                if e%q==0:
                    w*=Fraction(q*q,q*q-1) if (p-1)//e%q==0 else Fraction(q,q+1)
            key=keys[p]
            by_key[key]=by_key.get(key,0)+w
        weights[mask]=by_key
    best={mask:(Fraction(0),None) for mask in masks}
    for phases,pts in models:
        factors={}
        for d,a,b in set(keys[p] for p in tail):
            counts=[0]*d
            for k,l in pts:
                counts[(a*k+b*l)%d]+=1
            factors[d,a,b]=Fraction(d*max(counts),len(pts))
        for mask,weights_by_key in weights.items():
            bound=sum(weights_by_key[key]*value for key,value in factors.items())
            if bound>best[mask][0]:
                best[mask]=bound,phases
    largest=max(best,key=lambda mask:best[mask][0])
    result={"period":T,"prime_count":len(primes),"limit":args.limit,
            "full_gcd":args.full_gcd,"phase_orbits":len(models),
            "universal_mask":largest,
            "bounds":{",".join(map(str,mask)) or "none":
                      {"value":str(v),"decimal":float(v),"phases":p}
                      for mask,(v,p) in best.items()}}
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=="__main__":
    main()
