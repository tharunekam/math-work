"""Stronger integer-only exclusion using distinct available singleton prime bases."""
from bisect import bisect_left
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from sympy import integer_nthroot
import json
from terminal_singleton_bound import primes

def D(n):return 10**len(str(n))
G=Q(10**27,402245102011858274169)
P=primes(2_000_000)
buckets=[[] for _ in range(101)]
for p in P:
    if p not in (2,5):
        score=min(p,(10*D(p)+p-1)//p)
        assert 1 <= score <= 100
        buckets[score].append(p)
def upper_product(limit,s):
    remaining=s
    val=1
    for score in range(100,0,-1):
        count=min(remaining,bisect_left(buckets[score],limit))
        if count:
            val*=score**count
            remaining-=count
            if not remaining:return val
    return None
def search(j):
    e0=10**j;coarse={'2':139,'3':2126}[str(j)]
    result=[]
    for s in range(coarse,coarse+2500):
        cap=(G.numerator*100**s*e0-1)//G.denominator
        highest,_=integer_nthroot(cap,e0-2)
        assert highest<P[-1]
        # q cannot equal 2 or 5 when s>=139, so there are s+3 primes.
        smallest=P[s+2]
        if highest<smallest:result.append([s,int(highest),smallest,0]);continue
        # Split possible q by narrow adjacent integer blocks. These are
        # deliberately supersets: using primes >=q inside a block can only
        # make its singleton product upper bound larger.
        step=max(24,(highest-smallest)//38)
        failed=0;compatible=False
        for lo in range(smallest,highest+1,step):
            hi=min(highest,lo+step-1)
            if bisect_left(P,lo)==bisect_left(P,hi+1):continue
            # Only distinct primes strictly below the slab's upper endpoint contribute.
            best=upper_product(hi,s)
            if best is None:continue
            if G.numerator*best*e0>G.denominator*lo**(e0-2):
                compatible=True;break
            failed+=1
        result.append([s,int(highest),smallest,failed])
        if compatible:
            singles=[p for p in P if p not in (2,5)][:s]
            floor=10**j*P[s+2]**e0*prod(singles)
            return {'at_least_singleton_primes':s,'first_unexcluded_maximal_prime_lower_bound':P[s+2],
                    'lower_bound_decimal_digits':len(str(floor)),'smaller_counts_examined':result[:-1]}
    raise ValueError('extend prime sieve')
import sys
sys.set_int_max_str_digits(0)
j=int(sys.argv[1]);res=search(j);Path('terminal-singleton-distinct-'+str(j)+'.json').write_text(json.dumps(res,separators=(',',':'))+'\n');print({k:v for k,v in res.items()if k!='smaller_counts_examined'})
