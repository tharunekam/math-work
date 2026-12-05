"""Enumerate coefficient triples with square products at two prescribed inputs.

Pairs of squarefree kernels are vertices in two tagged copies of prime squareclasses.
Each edge partitions one coefficient's odd prime occurrences between its endpoints.
Triangles encode all three distinct nonidentity coefficient signatures.
"""
from collections import defaultdict
from itertools import combinations, product
from math import isqrt
import argparse
import json

def sieve(limit):
    smallest = list(range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if smallest[p] == p:
            for n in range(p*p, limit+1, p):
                if smallest[n] == n:
                    smallest[n] = p
    return smallest

def partitions(n, smallest):
    size = 1
    divisors = [1]
    while n > 1:
        p = smallest[n]
        odd = False
        while n % p == 0:
            n //= p
            odd = not odd
        if odd:
            size *= p
            divisors += [v*p for v in divisors]
    return size, divisors

def triples(lo, hi, x, y):
    sp = sieve(max(x,y)*hi + 1)
    buckets = defaultdict(list)
    divisor_pairs = {}
    for a in range(lo, hi+1):
        s, ds = partitions(a*x+1, sp)
        t, dt = partitions(a*y+1, sp)
        buckets[s,t].append(a)
        if (s,t) not in divisor_pairs:
            divisor_pairs[s,t] = ds,dt
    ones = buckets.get((1,1), [])
    yield from combinations(ones,3)
    neighbors = defaultdict(set)
    for (s,t), values in buckets.items():
        if (s,t) == (1,1):
            continue
        for pair in combinations(values,2):
            for c in ones:
                yield tuple(sorted((*pair,c)))
        ds, dt = divisor_pairs[s,t]
        for d,e in product(ds,dt):
            u, v = (d,e),(s//d,t//e)
            if u < v:
                neighbors[u].add(v)
                neighbors[v].add(u)
    # Orient edges by increasing graph degree. Every triangle has a unique bottom.
    rank = {v:i for i,v in enumerate(sorted(neighbors,key=lambda u:(len(neighbors[u]),u)))}
    forward = {u:{v for v in adj if rank[v]>rank[u]} for u,adj in neighbors.items()}
    def edge(u,v):
        return buckets[u[0]*v[0],u[1]*v[1]]
    for u,adj in forward.items():
        for v in adj:
            for w in adj.intersection(forward[v]):
                for vals in product(edge(u,v),edge(u,w),edge(v,w)):
                    yield tuple(sorted(vals))

def square(t,n):
    a,b,c=t
    v=(a*n+1)*(b*n+1)*(c*n+1)
    return isqrt(v)**2 == v

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    for key in ('lo','hi','x','y'):
        p.add_argument(key,type=int)
    p.add_argument('--audit',action='store_true')
    args=p.parse_args()
    assert 0 < args.lo < args.hi and 0 < args.x < args.y
    found=list(triples(args.lo,args.hi,args.x,args.y))
    assert len(found)==len(set(found))
    if args.audit:
        correct={t for t in combinations(range(args.lo,args.hi+1),3) if square(t,args.x) and square(t,args.y)}
        assert correct==set(found)
    print(json.dumps({'lo':args.lo,'hi':args.hi,'x':args.x,'y':args.y,'triples':sorted(found)},separators=(',',':')))
