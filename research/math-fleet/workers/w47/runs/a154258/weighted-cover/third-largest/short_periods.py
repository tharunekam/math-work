"""Factor the exact common divisors for all short eligible full Fibonacci periods."""
from collections import Counter
from math import gcd,prod
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'second-largest'/'colliders'))
from check import factor_batch,certify_primes

def catalog(limit,width,threshold):
    fib=[0,1]
    for n in range(width):fib.append(fib[-1]+fib[-2])
    indices=[k for k in range(1,width+1) if limit%k==0]
    g={n:gcd(fib[n],fib[n+1]-1) for n in indices}
    fs=dict(factor_batch(sorted(set(g.values()))))
    assert all(prod(factors)==value for value,factors in fs.items())
    pset={p for factors in fs.values() for p in factors}
    proof=certify_primes(pset)
    qs={}
    for p in sorted(pset):
        if p<threshold:continue
        t=next(k for k in indices if g[k]%p==0)
        a,b=0,1
        for k in range(1,t+1):
            a,b=b,(a+b)%p
            assert ((a,b)==(0,1))==(k==t)
        qs[p]=t
    return {'period_divisor':limit,'max_period':width,'minimum_prime':threshold,
            'primality':proof,'gcds':{n:{'v':g[n],'factors':dict(Counter(fs[g[n]]))} for n in indices},
            'candidates':qs}

if __name__=='__main__':
    print(json.dumps(catalog(*map(int,sys.argv[1:])),indent=2))
