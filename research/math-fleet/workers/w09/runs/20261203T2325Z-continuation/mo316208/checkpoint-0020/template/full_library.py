"""Enumerate exact reciprocal-zero patterns; retain inclusion-minimal conformal patterns."""
import argparse
import collections
import functools
import json
import math
import time
from search import moduli,simplify
p=argparse.ArgumentParser();p.add_argument('r',type=int);p.add_argument('output');args=p.parse_args()
r=args.r;M=math.lcm(*range(1,r+1)); options={d:{-1,0,1} for d in range(1,r+1)};co={d:M//d for d in options}
simplify(options,moduli(co,M),co);ds=[d for d in options if 1 in options[d]]
def priority(d):
    scores=[]
    for p in range(2,r+1):
        if any(p%i==0 for i in range(2,math.isqrt(p)+1)):continue
        if d%p==0:
            n=d;t=0
            while n%p==0:t+=1;n//=p
            scores.append((p*(p**(t-1)),p))
    return max(scores,default=(0,0)),d
ds.sort(key=priority,reverse=True);n=len(ds)
suffix_gcd=[0]*(n+1);bounds=[0]*(n+1)
for i in reversed(range(n)):
    suffix_gcd[i]=math.gcd(suffix_gcd[i+1],co[ds[i]])
    bounds[i]=co[ds[i]]+bounds[i+1]
hits=[];s=[]
def dfs(i,z):
    if abs(z)>bounds[i] or (suffix_gcd[i] and z%suffix_gcd[i]):return
    if i==n:
        if len(s)>0:
            v=tuple(sorted(s,key=abs));hits.append(tuple(c*(1 if v[-1]>0 else -1) for c in v))
        return
    d=ds[i];dfs(i+1,z)
    for k in ([1,-1] if s else [1]):
        s.append(k*d);dfs(i+1,z+k*co[d]);s.pop()
dfs(0,0)
print('found',len(hits),flush=True)
def bits(h):
    return sum(1<<(2*abs(d)+(d<0)) for d in h)
fund=[];keep=[]
for h in sorted(hits,key=len):
    pos=bits(h);neg=bits([-d for d in h])
    if any((pos&v)==v or (neg&v)==v for v in fund):continue
    fund.append(pos);keep.append(h)
keep.sort(key=lambda s:(abs(s[-1]),len(s),s))
with open(args.output,'w') as f:json.dump(keep,f)
print('irreducible',len(keep),'lengths',dict(collections.Counter(map(len,keep))),flush=True)
