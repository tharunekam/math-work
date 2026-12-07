"""Exhaustively classify every legal residual of each deepest root by a prime divisor or full trial."""
import collections
import gzip
import hashlib
import json
import math
from pathlib import Path

base=Path(__file__).resolve().parent
cases=json.loads(gzip.decompress((base/'highest-cases.json.gz').read_bytes()))
cap=max(r['m'] for r in cases)
sieve=bytearray(b'\1')*(cap+1)
sieve[:2]=b'\0\0'
for q in range(2,math.isqrt(cap)+1):
    if sieve[q]: sieve[q*q::q]=bytes((cap-q*q)//q+1)
primes=[q for q in range(2,cap+1) if sieve[q]]
def trial(p):
    for q in primes:
        if q*q>p:return None
        if p%q==0:return q
    # Inputs are strictly below cap²+2 and the even shift is at least 2.
    assert primes[-1]**2>=p or cap**2>=p
    return None
fib=[0,1]
while fib[-1]<=cap**2+2:
    fib.append(fib[-2]+fib[-1])
certs=[]
digests=[]
for entry in cases:
    m=entry['m'];n=m*m+2
    assert sieve[m] and n%2
    candidates=collections.defaultdict(list)
    for i in range(2,len(fib)):
        for j in range(2,len(fib)):
            p=n-fib[i]-fib[j]**2
            if p>=3 and p%2 and (fib[i]%2 or fib[j]%2):candidates[p].append((i,j))
    actual=[]
    not_prime=[]
    for p,ij in sorted(candidates.items()):
        d=trial(p)
        if d is None:actual.extend([i,j,p] for i,j in ij)
        else:
            assert 1<d<p and p%d==0
            not_prime.append([p,d])
    assert sorted(actual)==sorted(entry['all_witnesses'])
    h=min(min(w[:2]) for w in actual)
    optimal=[w for w in actual if min(w[:2])==h]
    assert h==entry['height'] and sorted(optimal)==sorted(entry['witnesses'])
    assert sum(len(v) for v in candidates.values())==sum(len(candidates[p]) for p,_ in not_prime)+len(actual)
    certs.append(dict(root=m,n=n,minimum_index=h,legal_index_pairs=sum(map(len,candidates.values())),
        prime_witnesses=sorted(actual),optimal_witnesses=sorted(optimal),
        distinct_composite_residuals_and_smallest_prime_divisors=not_prime))
    digests.append(dict(root=m,min_index=h,all_pairs=sum(map(len,candidates.values())),
        distinct_residuals=len(candidates),positive_pairs=len(actual),optimal_pairs=len(optimal),
        composite_values=len(not_prime),lower_pairs=entry['rejected_lower_pairs'],lower_composite_values=len(entry['lower_divisors'])))
raw=json.dumps(certs,sort_keys=True,separators=(',',':')).encode()
encoded=gzip.compress(raw,compresslevel=9,mtime=0)
(base/'deep-complete.json.gz').write_bytes(encoded)
summary=dict(cases=digests,sha256=hashlib.sha256(encoded).hexdigest(),bytes=len(encoded))
(base/'deep-receipt.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
print(json.dumps(summary))
