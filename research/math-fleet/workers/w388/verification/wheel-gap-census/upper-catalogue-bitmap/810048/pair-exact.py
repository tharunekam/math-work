"""Exact fixed-profile extensions when a small number of new primes can repair both arms."""
from bisect import bisect_left
from pathlib import Path
from math import isqrt
import json,hashlib,sys,time
D=Path(__file__).parent
v=json.loads((D/'gap-769552.json').read_bytes());H=v['gap']-1;cut=v['last_prime'];N=int(sys.argv[1]) if len(sys.argv)>1 else 1960
B=70000;top=162000
mask=bytearray(b'\1')*(top+1);mask[:2]=b'\0\0'
for p in range(2,isqrt(top)+1):
    if mask[p]:mask[p*p::p]=bytes(len(mask[p*p::p]))
ps=[i for i in range(2,cut+1)if mask[i]];fresh=[i for i in range(cut+1,top+1)if mask[i]][:N]; arms=[]
for orientation,origin in [(-1,0),(1,H+1)]:
    cov=bytearray(B+1)
    for p,res in zip(ps,v['residues']):
        t=orientation*(res-origin)%p;cov[t::p]=bytes([1])*len(cov[t::p])
    arms.append([i for i,h in enumerate(cov)if not h])
L,R=arms;lookup={r:j for j,r in enumerate(R)}
minimum=min(bisect_left(L,a)+bisect_left(R,B-a) for a in range(B+1))
assert 4*fresh[-1]<H+1 and H+B<8*fresh[0] and B<fresh[0]
potential=[q for q in fresh if H+1<=6*q<=H+B]
assert N+len(potential)<minimum
pairs={}
for q in potential:
    s=6*q-H-1; pairs[q]=[(i,lookup[s-l])for i,l in enumerate(L)if s-l in lookup]
rows=[];calls=0
def choose(P,need,usedL,usedR):
    global calls
    calls+=1
    if need==0:return []
    P=[(q,[(a,b)for a,b in es if a not in usedL and b not in usedR])for q,es in P]
    P=[(q,e)for q,e in P if e];P.sort(key=lambda v:len(v[1]))
    if min(len(P),len({a for _,es in P for a,b in es}),len({b for _,es in P for a,b in es}))<need:return None
    q,edges=P[0]
    for a,b in edges:
        r=choose(P[1:],need-1,usedL|{a},usedR|{b})
        if r is not None:return [(q,a,b)]+r
    return choose(P[1:],need,usedL,usedR) if need<len(P)else None
for r in range(1938,N+1):
    ending=fresh[r-1];P=[(q,es) for q,es in pairs.items()if q<=ending and es];cap=len(P)
    best0=max(L[i]+R[r-i]for i in range(r+1))
    candidates=[]
    for k in range(cap+1):
        for i in range(k,r+1):
            j=r+k-i
            if j<k or i>=len(L)or j>=len(R):continue
            w=L[i]+R[j]
            if best0<=w<B:candidates.append((w,i,j,k))
    candidates.sort(reverse=True)
    before=calls
    for w,i,j,k in candidates:
        edges=[(q,[(a,b)for a,b in es if a<i and b<j])for q,es in P]
        match=choose(edges,k,set(),set())
        if match is not None:
            rows.append(dict(r=r,q=ending,width=H+w,one_per_prime_width=H+best0,left=i,right=j,extra_pairs=k,colors_with_any_edge=cap,matching=match,calls=calls-before))
            print(r,ending,H+w,H+best0,i,j,k,calls-before,flush=True);break
    else:raise AssertionError('lower construction absent')
j=dict(cutoff=cut,source_sha256=hashlib.sha256((D/'gap-769552.json').read_bytes()).hexdigest(),B=B,min_old_survivors_at_B=minimum,largest_r=N,potential_color_count=len(potential),rows=rows)
(D/f'pair-exact-{N}.json').write_text(json.dumps(j,separators=(',',':'))+'\n')
