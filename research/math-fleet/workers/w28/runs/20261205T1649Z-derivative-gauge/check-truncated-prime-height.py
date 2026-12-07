"""Exact finite checks of residual weight, Farey distinctness, and insertion counts."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from collections import defaultdict
import json

def all_rows(primes):
    for count in range(len(primes)+1):
        for s in combinations(primes,count): yield s

def main():
    primes=[2,3,5,7,11,13,17,19,23,29]
    rows=list(all_rows(primes)); weight={p:min(Q(1),Q(6,p)) for p in primes}
    Z=prod(1+weight[p] for p in primes)
    assert sum(prod(weight[p] for p in s) for s in rows)==Z
    for p in primes:
        mass=sum(prod(weight[q] for q in s) for s in rows if p in s)
        assert mass==Z*weight[p]/(1+weight[p])
    ratio={prod(s): Q(prod(p-1 for p in s),prod(s)) for s in rows}
    assert len(set(ratio.values()))==len(ratio)
    grouped=tests=0
    for H in (16,32,64,128):
        for center in (Q(1,3),Q(1,2),Q(2,3),Q(3,4)):
            available=defaultdict(list)
            for s in rows:
                m=prod(s)
                if not center+Q(1,2*H)<=ratio[m]<=center+Q(1,H):continue
                for factors in all_rows(s):
                    b=prod(factors)
                    if b>2*H:continue
                    scale=0
                    while b*b>4**scale*H:scale+=1
                    available[m//b,scale].append(b);tests+=1
            for (residual,i),bs in available.items():
                assert len(set(bs))==len(bs)
                vals=sorted(ratio[b] for b in bs)
                assert all(B-A>=Q(1,4**i*H) for A,B in zip(vals,vals[1:]))
                assert len(bs)<=1+Q(4**i,2)/ratio[residual]
                grouped+=1
    print(json.dumps({'squarefree_labels':len(rows),'distinct_ratios':len(ratio),
        'weighted_prime_marginals':len(primes),'insertion_records':tests,'checked_groups':grouped},indent=2))
if __name__=='__main__':main()
