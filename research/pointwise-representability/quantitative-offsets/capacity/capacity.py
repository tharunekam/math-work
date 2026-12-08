"""Exact p-adic incidence capacities for finite sets of Sun offsets; Python 3.9+."""
from collections import Counter,defaultdict
from itertools import product
from math import isqrt
import argparse,json


def sieve(limit):
    keep=bytearray([1])*(limit+1)
    keep[:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if keep[p]:
            keep[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(3,limit+1,4) if keep[p]]


def candidates(r,limit):
    def powers(base):
        v=1
        while v<=limit:
            yield v
            v*=base
    def terms(base):
        return {a*v for a,v in product((1,4,16,64),powers(base)) if a*v<=limit}
    a,c=terms(9),terms(25)
    return sorted({x+y for x in a for y in c if x+y<=limit and (r-x-y)%8 in (1,2,5)})


def capacity(values,p):
    # Fix n modulo successively higher powers of p. Only the matching
    # branch can obtain larger valuation; other children exit at depth e.
    if p>len(values):
        return max(Counter(v%p for v in values).values())
    def node(group,place,depth):
        if len(group)==1:
            return 1
        children=defaultdict(list)
        for v in group:
            children[(v//place)%p].append(v)
        if depth%2 and len(children)<p:
            return len(group)
        return max(((len(group)-len(g)) if depth%2 else 0)+node(g,place*p,depth+1)
                   for g in children.values())
    return node(values,1,0)


def compute(values,primes):
    # All larger primes have capacity at most one, since the offsets are
    # distinct and span a shorter interval than the prime.
    capacities=sorted(((capacity(values,p),p) for p in primes), key=lambda t:(-t[0],t[1]))
    threshold=2*len(values)
    partial=0
    first=[]
    for value,p in capacities:
        if partial>=threshold:
            break
        first.append((p,value));partial+=value
    assert partial>=threshold
    return dict(offsets=len(values),min_offset=values[0],max_offset=values[-1],
                incidences_required=threshold,minimum_distinct_primes=len(first),
                previous_capacity_sum=partial-first[-1][1],capacity_sum=partial,largest_capacities=first)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--limit',type=int,default=1048576)
    args=a.parse_args()
    primes=sieve(args.limit)
    print(json.dumps(dict(limit=args.limit,scale=[1,4,16,64],
                          rows={r:compute(candidates(r,args.limit),primes) for r in [1,2,3,5,6,7]}),indent=2))
