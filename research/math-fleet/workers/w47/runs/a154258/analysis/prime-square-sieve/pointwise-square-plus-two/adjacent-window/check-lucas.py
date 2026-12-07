"""Replay every Lucas node and every adjacent-square witness with Python standard-library arithmetic."""
import gzip
import hashlib
import json
from math import isqrt,prod
from pathlib import Path

root=Path(__file__).resolve().parent
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
fib=[0,1]
while len(fib)<64:
    fib.append(fib[-2]+fib[-1])
small=lambda n:n>=2 and all(n%d for d in range(2,isqrt(n)+1))
known={n for n in range(2,98) if small(n)}
nodes=0
with gzip.open(root/"lucas-certificates.txt.gz", "rt") as f:
    for line in f:
        p,g,*factors=map(int,line.split())
        assert p>97 and p not in known and 1<g<p
        assert prod(factors)==p-1 and all(q in known for q in factors)
        assert pow(g,p-1,p)==1 and all(pow(g,(p-1)//q,p)!=1 for q in set(factors))
        known.add(p);nodes+=1
cap=2_000_000
sieve=bytearray(b'\1')*(cap+1)
sieve[:2]=b'\0\0'
for q in range(2,isqrt(cap)+1):
    if sieve[q]:
        sieve[q*q::q]=bytes((cap-q*q)//q+1)
abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
indices="".join((root/"index-pairs.txt").read_text().split())
last=rank=0
for m in range(23,cap+1):
    if not sieve[m]:
        continue
    i,j=(abc.index(c) for c in indices[2*rank:2*rank+2])
    p=m*m+2-fib[i]-fib[j]**2
    assert 1<i and 1<j and fib[i]%2 and fib[j]%2
    assert p in known and p%2 and (m-1)**2<p<m*m and p>last
    assert p+fib[i]+fib[j]**2==m*m+2
    rank+=1;last=p
assert rank==148925 and len(indices)==2*rank and nodes==288763
print(json.dumps(dict(root_lower=23,root_upper_inclusive=cap,prime_roots=rank,
  distinct_prime_residuals=rank,lucas_nodes=nodes,small_prime_leaves=25,
  witness_sha256=digest(root/"index-pairs.txt"),certificate_sha256=digest(root/"lucas-certificates.txt.gz"),
  smallest_residual=23**2+2-fib[abc.index(indices[0])]-fib[abc.index(indices[1])]**2,
  largest_residual=last),sort_keys=True))
