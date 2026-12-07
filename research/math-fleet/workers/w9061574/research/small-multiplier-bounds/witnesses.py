"""Prove finite lower bounds on a possible Erdős 203 multiplier by Lucas certificates.

Every admitted witness is a primitive root modulo 2^k 3^l m + 1 of order p-1.
Fermat is only a rejection filter. All prime factors of p-1 are certified through
the explicit factorization of m by the deterministic smallest-prime-factor sieve.
"""
from array import array
from collections import Counter
from hashlib import sha256
from math import gcd,isqrt,prod
import argparse,json

def smallest_factors(bound):
    sieve=array('I',range(bound+1))
    for p in range(2,isqrt(bound)+1):
        if sieve[p]!=p:continue
        for n in range(p*p,bound+1,p):
            if sieve[n]==n:sieve[n]=p
    return sieve

def solve(bound,emit=None):
    sieve=smallest_factors(bound)
    coefficients=sorted((2**k*3**l,k,l) for k in range(1,60) for l in range(38)
                       if (2**k*3**l)*bound < 2**63)
    if not coefficients:raise ValueError('bound too large for configured range')
    digest=sha256(); hist=Counter();largest=(0,);late=(0,);checked=0
    for m in range(1,bound+1,2):
        if m%3==0:continue
        f=[2];n=m
        while n>1:
            q=sieve[n];f.append(q)
            while n%q==0:n//=q
        for index,(c,k,l) in enumerate(coefficients):
            p=c*m+1
            if any(p!=q and p%q==0 for q in (3,5,7,11,13,17,19,23,29,31,37,41)):
                continue
            if pow(2,p-1,p)!=1:continue
            factors=f+[3] if l else f
            g=next((a for a in range(2,min(128,p))
                    if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in factors)),None)
            if g is None:continue
            # Factor reconstruction is independent of the witness search.
            rest=p-1
            for q in set(factors):
                assert q==2 or (q<=bound and sieve[q]==q) or q==3
                while rest%q==0:rest//=q
            assert rest==1
            row=f'{m},{k},{l},{p},{g}\n'.encode()
            if emit:emit.write(row)
            digest.update(row);hist[k,l]+=1;checked+=1
            largest=max(largest,(p,m,k,l,g));late=max(late,(index+1,m,k,l,p,g))
            break
        else:raise RuntimeError(f'no certified witness for {m}')
    assert checked==sum(gcd(n,6)==1 for n in range(1,bound+1))
    return dict(bound=bound,certified_multipliers=checked,trace_sha256=digest.hexdigest(),
        largest_prime=dict(zip(('p','m','k','l','g'),largest)),
        longest_search=dict(zip(('rank','m','k','l','p','g'),late)),
        exponents_used={f'{k},{l}':v for (k,l),v in sorted(hist.items())})

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('bound',type=int)
    parser.add_argument('--rows',help='optional exact per-multiplier Lucas trace')
    options=parser.parse_args()
    if options.rows:
        with open(options.rows,'wb') as out: receipt=solve(options.bound,out)
    else:receipt=solve(options.bound)
    print(json.dumps(receipt,sort_keys=True,indent=2))
