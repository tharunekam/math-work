"""Find all rational dual charts with at least two positive marked rows in a finite row catalog."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys, json
from sympy import divisors

PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83)
NONRESIDUES = {p: set(range(1,p)) - {x*x % p for x in range(1,p)} for p in PRIMES}

@lru_cache(120000)
def signature(n):
    value = 0
    for i,p in enumerate(PRIMES):
        power = 0
        m = n
        while m % p == 0:
            m //= p
            power ^= 1
        value |= (power + 2*(m%p in NONRESIDUES[p])) << (2*i)
    return value

@lru_cache(12000)
def divisor_list(n):
    return tuple(map(int,divisors(n)))

def search(xs,rows):
    buckets = defaultdict(list)
    origins = defaultdict(set)
    delta = gcd(xs[1]-xs[0],xs[2]-xs[0])
    possible = compared = 0
    for a,denom in sorted(rows):
        factors = [denom+a*x for x in xs]
        common = gcd(factors[0],delta)
        product = prod(factors)
        sig = signature(factors[0]) ^ signature(factors[1]) ^ signature(factors[2])
        options = divisor_list(a*common)
        possible += len(options)
        entries = []
        for u in options:
            key = sig ^ signature(u)
            for b,other,v,S in buckets[key]:
                det = a*other-b*denom
                if det==0:
                    continue
                p,rem = divmod(u*other-v*denom,det)
                if rem:
                    continue
                q,rem = divmod(a*v-b*u,det)
                if rem:
                    continue
                if q<=0 or gcd(q,p)!=1 or p>=q*xs[0]:
                    continue
                D = gcd(q*xs[0]-p,delta)
                if a*D%u or b*D%v:
                    continue
                compared += 1
                r = q*u*product
                s = q*v*S
                if isqrt(r)**2 == r and isqrt(s)**2==s:
                    origins[p,q].update((a*D//u,b*D//v))
            entries.append((key,(a,denom,u,product)))
        for key,e in entries:
            buckets[key].append(e)
    out=[]
    for (p,q),hits in origins.items():
        diffs = [q*x-p for x in xs]
        D = gcd(*diffs)
        abc = tuple(v//D for v in diffs)
        assert all(isqrt(prod(1+a*x for a in abc))**2 == prod(1+a*x for a in abc) for x in hits)
        out.append([abc,sorted(hits),[p,q]])
    return possible,compared,out

if __name__ == '__main__':
    src=json.loads(Path(sys.argv[1]).read_text())
    bound=int(sys.argv[2])
    models={}
    for abc,marks in src:
        for xs in combinations(marks,3):
            models.setdefault(tuple(xs),set()).update(abc)
    catalog={(r,s) for r in range(1,bound+1) for s in range(1,bound+1) if gcd(r,s)==1} | {(r,1) for r in range(1,129)}
    for xs,rows in sorted(models.items()):
        possible,compared,out=search(xs,{(a,1) for a in rows}|catalog)
        print(json.dumps([xs,possible,compared,out],separators=(',',':')),flush=True)
