"""Certify which pairs of changed prime rows can repair every private site in the common core."""
import math,json,sys,collections
from pathlib import Path
import numpy as np
d=Path(__file__).parent
B=int(sys.argv[1])if len(sys.argv)>1 else 10000
src=json.load((d/'gap-769552.json').open());H=src['gap']-1;res=src['residues'];F=bytearray([1])*(105534);F[:2]=bytes(2)
for p in range(2,math.isqrt(len(F))+1):
    if F[p]:F[p*p::p]=bytes(len(F[p*p::p]))
primes=[p for p,b in enumerate(F)if b];n=len(primes);assert n==len(res)
lo=1+B;hi=H-B;ct=np.zeros(hi-lo+1,dtype=np.uint8)
for p,a in zip(primes,res):ct[(a-lo)%p::p]+=1
free=[];gcds=[];priv=[];sieve=bytearray(F)
def prime_factors(z):
    fs=[];v=z
    for p in primes:
        if p*p>v:break
        if v%p:continue
        fs.append(p)
        while v%p==0:v//=p
    if v>1 and v<=primes[-1]:fs.append(v)
    return fs
for j,(p,a)in enumerate(zip(primes,res)):
    first=lo+(a-lo)%p
    vals=np.arange(first,hi+1,p);unique=vals[ct[vals-lo]==1]
    g=0
    for val in unique[1:]:g=math.gcd(g,int(val-unique[0]))
    gcds.append(g);priv.append(len(unique))
    if not g:free.append(j)
adj=[set()for _ in primes];ids={p:i for i,p in enumerate(primes)}
for i,p in enumerate(primes):
    cand=range(n)if gcds[i]==0 else (ids[q]for q in prime_factors(gcds[i]) if q in ids)
    for j in cand:
        if j==i or gcds[j]%p:continue
        adj[i].add(j)
pairs=[(i,j)for i in range(n)for j in adj[i]if i<j]
active=[i for i,a in enumerate(adj)if a]
audit=dict(band=B,core=[lo,hi],old_width=H,compatible_pairs=len(pairs),compatible_changed_rows=len(active),
    smallest_compatible_row=min(primes[i]for i in active),min_single_free_prime=min((primes[i]for i,v in enumerate(priv)if v==0),default=None),
    unrestricted_private_count=len(free),smaller_than_band=[[primes[i],priv[i],gcds[i],len(adj[i])]for i in active if primes[i]<=B],pairs_both_large=sum(primes[i]>B and primes[j]>B for i,j in pairs),single_free_primes=[primes[i]for i,v in enumerate(priv)if v==0])
(d/'eligible-pairs.json').write_text(json.dumps(audit,indent=2)+'\n')
print(audit)
