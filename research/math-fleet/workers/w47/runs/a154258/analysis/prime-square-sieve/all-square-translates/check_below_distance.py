"""Recover the sharp uniform distance when the prime summand must lie below its prime square."""
import argparse
import hashlib
import json
from bisect import bisect_right
from collections import Counter
from math import isqrt
from pathlib import Path

opt=argparse.ArgumentParser(description=__doc__)
opt.add_argument("witnesses",type=Path)
opt.add_argument("result",type=Path)
args=opt.parse_args()
raw=args.witnesses.read_bytes()
digest=hashlib.sha256(raw).hexdigest()
assert digest=="1ddc0efad1e4658d5036f04884125b78792a20c73b88eb3fe8ee6c2ef7bb1a77"
limit=2000000
sieve=bytearray(b"\x01")*(limit+1)
sieve[:2]=b"\x00\x00"
for p in range(2,isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((limit-p*p)//p+1)
primes=[p for p in range(2,limit+1) if sieve[p]]
f=[0,1]
while f[-1]<=(limit+1)**2:f.append(f[-1]+f[-2])
shifts={}
for i in range(2,len(f)):
    for j in range(2,len(f)):
        if f[i]+f[j]**2<=limit**2+2*limit and (f[i]%2 or f[j]%2):
            shifts.setdefault(f[i]+f[j]**2,(i,j))
small=sorted(h for h in shifts if h<=2*limit)
position=0;worst=0;attainers=[];min_square_span=Counter()
for m in primes[bisect_right(primes,1732050):]:
    for h in small[:bisect_right(small,2*m)]:
        i=raw[position];j=raw[position+1];position+=2
        assert i>=2 and j>=2 and (f[i]%2 or f[j]%2)
        d=f[i]+f[j]**2-h
        p=m*m-d
        assert 0<d and 2<p and p%2==1
        min_square_span[m-isqrt(p)]+=1
        if d>=worst:
            if d>worst:attainers=[];worst=d
            attainers.append([m,h,m*m+h,p,i,j])
assert position==len(raw)
def factor(x):
    for q in primes:
        if q*q>x:break
        if x%q==0:return q
    return None
certificates=[]
for m,h,n,p,i,j in attainers:
    assert factor(p) is None
    larger=[]
    for a in sorted(shifts):
        q=n-a
        if q<=p:break
        if q>=m*m or q%2==0:continue
        d=factor(q)
        assert d is not None,(q,a)
        larger.append([a,d])
    above=min((n-a,shifts[a]) for a in shifts if a<h and (n-a)%2 and factor(n-a) is None)
    certificates.append(dict(root=m,offset=h,target=n,largest_prime_below=p,
        smallest_prime_above=above[0],distance_above=above[0]-m*m,above_indices=above[1],
        attaining_indices=[i,j],original_indices=shifts[h],larger_odd_residuals=len(larger),
        shift_and_proper_factor=larger))
result=dict(root_range=[1732051,limit],roots=len(primes)-bisect_right(primes,1732050),
    inputs=position//2,witness_sha256=digest,sharp_below_only_distance=worst,
    square_intervals_retreated=dict(sorted(min_square_span.items())),attainers=certificates,
    universal_coverage="The previously prime-certified witness for every input lies within this distance below m².",
    sharpness="The supplied attained prime is rechecked by trial division. Each larger eligible odd residual below that square has an explicit proper divisor.")
args.result.write_text(json.dumps(result,indent=2)+"\n")
print(worst,[(x['root'],x['offset'],x['largest_prime_below'],x['larger_odd_residuals']) for x in certificates],dict(sorted(min_square_span.items())),flush=True)
