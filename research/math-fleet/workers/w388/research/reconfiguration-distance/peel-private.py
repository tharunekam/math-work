"""Eliminate prime rows which cannot change within a k-row modification on a shared interval."""
from pathlib import Path
import sys,json,math,heapq,collections,time
import numpy as np
d=Path(__file__).parent;src=json.loads((d/'gap-769552.json').read_bytes())
res=src['residues'];lo=10001;hi=src['gap']-1-10000;w=hi-lo+1
F=bytearray([1])*105534;F[:2]=bytes(2)
for p in range(2,math.isqrt(len(F))+1):
    if F[p]:F[p*p::p]=bytes(len(F[p*p::p]))
ps=[p for p,flag in enumerate(F)if flag];ct=np.zeros(w,dtype=np.uint8)
for p,a in zip(ps,res):ct[(a-lo)%p::p]+=1
private=[]
for p,a in zip(ps,res):
    pos=np.arange(lo+(a-lo)%p,hi+1,p)
    private.append(pos[ct[pos-lo]==1])
capacities={}
def possible(i,live,k):
    values=private[i];n=len(values);q=ps[i]
    if n<k:return True
    heap=[0]*(k-1);total=0
    for j in live:
        if j==i:continue
        p=ps[j];cap=1+(w-1)//(p*q)
        if cap<=heap[0]:break
        key=i,j
        if key not in capacities:
            if cap==1:dmax=1
            elif n<100: dmax=max(collections.Counter(map(int,values%p)).values())
            else:dmax=int(np.bincount(values%p,minlength=p).max())
            capacities[key]=dmax
        a=capacities[key]
        if a>heap[0]:total+=a-heapq.heapreplace(heap,a)
        if total>=n:return True
    return False
output=[]
for k in map(int,sys.argv[1:]or ['2','3','4','5','6','7','8']):
    live=list(range(len(ps)));rounds=[]
    while True:
        after=[i for i in live if possible(i,live,k)]
        if len(after)==len(live):break
        gone=set(live)-set(after)
        rounds.append(dict(removals=len(gone),min_prime=min(ps[i]for i in gone),max_prime=max(ps[i]for i in gone),
            remaining=len(after),min_remaining_prime=min(ps[i]for i in after)))
        live=after
    output.append(dict(changes=k,remaining=len(live),smallest_remaining=ps[live[0]],count_below_10000=sum(ps[i]<=10000 for i in live),max_private_remaining=max(len(private[i])for i in live),rounds=rounds))
    print(k,len(live),ps[live[0]],len(rounds),flush=True)
(d/'peel-private.json').write_text(json.dumps(dict(core=[lo,hi],source_gap=src['gap'],exact_capacity_evaluations=len(capacities),results=output),indent=2)+'\n')
