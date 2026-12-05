"""Extend the exact 19-wheel by all 23 CRT fibers, without allocating the full wheel."""
import argparse
import json
from math import gcd,prod
from exact import shifts,solve


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parity",type=int,choices=[0,1])
    args=parser.parse_args()
    parity=args.parity
    primes=[3,5,7,11,13,17,19]
    q=23
    m=prod(primes)
    points=shifts(10**18,parity)
    profiles=[]
    for a in range(q):
        eligible=[s for s in points if s%q!=a]
        stats=solve(eligible,primes,parity)
        u=stats["minimizing_residue"]
        r=u+m*((a-u)*pow(m,-1,q)%q)
        assert 0<=r<m*q and (r%m,r%q)==(u,a)
        assert sum(gcd(r-s,m*q)==1 for s in points)==stats["minimum"]
        profiles.append(dict(mod_23=a,eligible=len(eligible),minimum=stats["minimum"],
                             maximum=stats["maximum"],minimizing_classes=stats["minimizing_classes"],
                             minimizing_residue=r,counts_sha256=stats["counts_sha256"]))
    low=min(v["minimum"] for v in profiles)
    minima=[v for v in profiles if v["minimum"]==low]
    x=min(v["minimizing_residue"] for v in minima)
    period=q*m
    n=x if x%2==parity else x+period
    cutoff=points[-1]+3
    if n<cutoff:
        n+=2*period*((cutoff-n+2*period-1)//(2*period))
    assert n>=cutoff and n%2==parity and sum(gcd(n-s,period)==1 for s in points)==low
    print(json.dumps(dict(parity=parity,height=10**18,minimum=low,threshold=cutoff,
                          attaining_input=n,shift_count=len(points),wheel=period,
                          minimizing_classes=sum(v["minimizing_classes"] for v in minima),
                          maximum=max(v["maximum"] for v in profiles),profiles=profiles),indent=2))


if __name__=="__main__":
    main()
