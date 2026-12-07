"""Certify (by restricted small-prime branching) when a candidate row cannot be changed."""
from pathlib import Path
from math import isqrt
import sys, json, hashlib, heapq
import numpy as np
D=Path(__file__).resolve().parent
src=json.loads((D/'gap-769552.json').read_bytes())
lo,hi=10001,759551
rows=list(zip(*[map(int,line.split()) for line in (D/'pairs-input.txt').read_text().splitlines()]))
primes,old=list(rows[0]),list(rows[1])
assert len(primes)==len(src['residues'])==10070 and old==src['residues']
ct=np.zeros(hi-lo+1,dtype=np.uint8)
for p,a in zip(primes,old):ct[(a-lo)%p::p]+=1
def private(q):
    a=old[primes.index(q)]
    pos=np.arange(lo+(a-lo)%q,hi+1,q)
    return pos[ct[pos-lo]==1]
def obstruct(q,S,live,k,budget=300000):
    """True iff this procedure *proves* k new rows cannot repair the entire list S."""
    # Rescale all observations within their OLD q-class. At every other prime this
    # is a bijective coordinate change independent of the choice of its new class.
    assert len(S) and np.all((S-S[0])%q==0)
    S=(S-S[0])//q
    best=primes[-1]; calls=0; truncated=False; maxdepth=0
    def go(pos,ps,r,depth):
        nonlocal calls,truncated,maxdepth
        calls+=1;maxdepth=max(depth,maxdepth)
        if calls>budget:truncated=True;return False
        n=len(pos)
        if n==0:return False
        if r==0:return True
        if n<=r:return False
        span=int(pos[-1]-pos[0])
        heads=[]
        for p in ps:
            possible=1+span//p
            if len(heads)>=r and possible<=heads[0][0]:break
            residues=pos%p
            max_count=int(np.bincount(residues).max())
            if len(heads)<r:heapq.heappush(heads,(max_count,p))
            elif max_count>heads[0][0]:heapq.heapreplace(heads,(max_count,p))
        if sum(cap for cap,p in heads)<n:return True
        # Branch on the prime with largest exact capacity. Its class can cover
        # no observations (the omitted-prime branch), or one used residue class.
        cap,p=max(heads); remainder=[a for a in ps if a!=p]
        if not go(pos,remainder,r,depth+1):return False
        residues=pos%p
        counts=np.bincount(residues)
        for a in np.argsort(-counts):
            if not counts[a]:break
            if not go(pos[residues!=a],remainder,r-1,depth+1):return False
        return True
    ans=go(S,live,k,0)
    return dict(impossible=ans,calls=calls,max_depth=maxdepth,truncated=truncated)
if __name__=='__main__':
    from time import monotonic
    levels=list(map(int,sys.argv[1:])) or [5,6,7,8,10,12]
    result={}
    for k in levels:
        start=monotonic(); frozen=[]; details=[]
        for q in primes[:12]:
            S=private(q)
            # First small prefix of private sites is already a necessary cover.
            size=min(len(S),600)
            fixed=obstruct(q,S[:size],[p for p in primes if p not in frozen and p!=q],k-1,100000)
            details.append(dict(prime=q,sample=size,private=int(len(S)),**fixed))
            if not fixed['impossible']:break
            frozen.append(q)
        result[str(k)]=dict(frozen=frozen,details=details,elapsed=round(monotonic()-start,3))
        print(k,frozen,result[str(k)]['elapsed'],flush=True)
        (D/'conditional-rigidity.json').write_text(json.dumps(result,indent=2)+'\n')
