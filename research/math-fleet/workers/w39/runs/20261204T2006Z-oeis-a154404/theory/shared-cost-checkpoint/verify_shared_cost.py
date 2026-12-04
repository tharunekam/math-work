"""Check all primes and all 210 cases using only Python standard-library integers."""
import argparse
import gzip
import hashlib
import json
import math
from collections import defaultdict
from functools import cache
from pathlib import Path


@cache
def cost(q):
    return (q**1024).bit_length()-1


def fibonacci_pair(n):
    if n==0:
        return 0,1
    a,b=fibonacci_pair(n//2)
    d,e=a*(2*b-a),a*a+b*b
    return (e,d+e) if n%2 else (d,e)


def original_sums():
    fib=[fibonacci_pair(s)[0] for s in range(2,50)]
    catalan=[math.comb(2*t,t)//(t+1) for t in range(1,30)]
    assert max(fib)>10_000_000 and max(catalan)>10_000_000
    return {f+c for f in fib for c in catalan if f+c<=10_000_000}


def small_primes(end):
    return [p for p in range(2,end+1) if all(p%d for d in range(2,math.isqrt(p)+1))]


TRIAL=small_primes(math.isqrt(10_000_000))


@cache
def prime_factors(n):
    factors=[]
    for p in TRIAL:
        if p*p>n:
            break
        if n%p==0:
            factors.append(p)
            while n%p==0:
                n//=p
    if n>1:
        factors.append(n)
    return tuple(factors)


def check(table,r,shifts):
    weights=dict(table)
    assert len(table)==len(weights)>0
    assert all(z in shifts and math.gcd(r-z,210)==1 and type(w) is int and 0<w<=cost(31)
               for z,w in table)
    possible=set(small_primes(31))
    for i,(z,_) in enumerate(table):
        for t,_ in table[:i]:
            possible.update(prime_factors(abs(t-z)))
    possible.difference_update((2,3,5,7))
    total=sum(weights.values())
    for p in sorted(possible):
        mass=defaultdict(int)
        for z,w in table:
            mass[z%p]+=w
        total-=max(0,max(mass.values())-cost(p))
    return total


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--weights',type=Path,default=Path(__file__).with_name('weights.json.gz'))
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    data=args.weights.read_bytes()
    cases=json.loads(gzip.decompress(data))
    assert len(cases)==210
    shifts=original_sums()
    costs=[check(case,r,shifts) for r,case in enumerate(cases)]
    worst=min(costs)
    maximum_weight=max(w for case in cases for _,w in case)
    max_shift=max(z for case in cases for z,_ in case)
    threshold=max_shift+3
    assert worst==70535
    remaining={}
    for bits in (32,40,48,56,60,61,62,63,64,65,66,67,68):
        lower=[]
        for bound,table in zip(costs,cases):
            wmax=max(w for _,w in table)
            lower.append(max(0,(bound-1024*bits+wmax-1)//wmax))
        remaining[bits]=min(lower)
    result={'sha256_weights':hashlib.sha256(data).hexdigest(),'classes_checked':len(costs),'cost_scale':1024,
            'worst_cost_numerator':worst,'worst_residues':[r for r,v in enumerate(costs) if v==worst],
            'largest_weight':maximum_weight,'max_weighted_shift':max_shift,'first_uniform_threshold':threshold,
            'guaranteed_distinct_residuals_for_fresh_radical_at_most_2_to_bits':remaining,
            'full_bound_numerators_in_residue_order':costs}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    print('Verified',len(cases),'classes; minimum numerator',worst,'at',result['worst_residues'],
          'threshold',threshold,'maximum weight',maximum_weight)
