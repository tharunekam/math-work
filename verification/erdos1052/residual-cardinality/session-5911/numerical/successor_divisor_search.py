"""Exact finite interval + successor-divisibility search for odd prime support.

In C∏(p+1)=B∏p, for the next sorted odd prime p the integer p+1 is
coprime to each remaining prime (including p); hence it divides B.
All branches and endpoints use integer arithmetic. Composite candidates passing
the elementary necessary tests are allowed. The final equality is linear in p.
"""
from collections import Counter
from math import prod
from pathlib import Path
import json
from odd_token_search import exponent_limit, weak_prime


def classify(n,k,slots=5):
    works=Counter();visits=Counter();peaks=Counter();out=[]
    for a in range(k-1,exponent_limit(n,slots)+1):
        c=2**a+1
        def go(b,remaining,lower,prefix):
            visits[remaining]+=1
            if c==b:
                out.append((a,prefix));return
            if c>b or remaining==0:
                return
            gap=b-c
            if remaining==1:
                p,r=divmod(c,gap)
                if r==0 and p>=lower and weak_prime(p): out.append((a,prefix+[p]))
                return
            lo=max(lower,(c+gap-1)//gap);hi=remaining*b//gap-1
            width=max(0,hi+1-lo)
            works[remaining]+=width;peaks[remaining]=max(peaks[remaining],width)
            for p in range(lo,hi+1):
                if weak_prime(p) and b%(p+1)==0:
                    go((b//(p+1))*p,remaining-1,p+1,prefix+[p])
        go(n*2**(a+1-k),slots,3,[])
    for a,ps in out:
        assert sorted(set(ps))==ps and len(ps)<=slots
        assert (2**a+1)*prod(p+1 for p in ps)==n*2**(a+1-k)*prod(ps)
    return dict(N=n,k0=k,slots=slots,largest_exponent=exponent_limit(n,slots),
                exponent_factor_pairs=out,nodes_by_remaining=dict(visits),
                scanned_interval_members=dict(works),maximum_width=dict(peaks))

if __name__=='__main__':
    cases=[classify(n,k) for n,k in [(41,6),(53,6),(31,5),(7,3)]]
    print(json.dumps(cases,indent=2))
