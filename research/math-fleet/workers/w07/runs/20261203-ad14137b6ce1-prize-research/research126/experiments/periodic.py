"""Period-lift constants for A=[1,X] intersect R (mod q)."""
import sys
from fractions import Fraction
from math import gcd
from random import Random

def sums_mask(mask, q):
    out = 0
    for i in range(q):
        if mask >> i & 1:
            out |= (mask << i) | (mask >> (q-i))
    return out & ((1<<q)-1)

def score(mask, q, hit):
    s = sums_mask(mask,q)
    return q / mask.bit_count() * sum(1/min(k for k,b in row if s & b) for row in hit)/len(hit)

def exact(mask,q):
    r=[i for i in range(q) if mask>>i & 1]
    s={(a+b)%q for a in r for b in r}
    uu=[i for i in range(q) if gcd(i,q)==1]
    ks=[next(k for k in range(1,q+1) if k*u%q in s) for u in uu]
    return q*sum(Fraction(1,k) for k in ks)/(len(r)*len(uu))

def exhaustive(q):
    hit = [[(k,1<<(k*u%q)) for k in range(1,q+1)] for u in range(q) if gcd(u,q)==1]
    best=(1.0,(1<<q)-1)
    seen={}
    for i in range(1,1<<q):
        s=sums_mask(i,q)
        if s not in seen or seen[s].bit_count()<i.bit_count():
            seen[s]=i
    for i in seen.values():
        v=score(i,q,hit)
        if v < best[0]-1e-12:
            best=v,i
    print(q, len(seen),best[0],exact(best[1],q),[i for i in range(q) if best[1]>>i &1],flush=True)

if __name__=="__main__":
    for q in map(int,sys.argv[1:]):exhaustive(q)
