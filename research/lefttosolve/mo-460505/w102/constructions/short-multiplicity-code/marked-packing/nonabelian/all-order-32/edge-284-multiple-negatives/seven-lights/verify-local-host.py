"""Replay each impossible compulsory edge from its full pencil of physical planes."""
from collections import Counter
import itertools,json,sys
from pathlib import Path
import numpy as np
N=3**7
D=np.array([[t//3**i%3 for i in range(7)]for t in range(N)],dtype=np.int16)
powers=3**np.arange(7)
canon=np.minimum(np.arange(N),((-D)%3)@powers)
# Construct the secant table by signed vector addition in the seven original coordinates.
plus=np.empty((N,N),dtype=np.int16)
for i in range(N):plus[i]=((D[i]+D)%3)@powers
minus=plus[np.arange(N),np.arange(N)]
S=canon[plus].astype(np.int16).tolist()
T=canon[plus[:,minus]].astype(np.int16).tolist()
rays=[i for i in range(1,N)if canon[i]==i]
def sec(a,b):return (S[a][b],T[a][b])
def run(line,first):
    lab,z,n,*v=map(int,line.split())
    hidx,p=first;hs=v[:6];K=set(v[:n]);B=[v[i:i+4] for i in range(n,len(v),4)]
    covered={h:set().union(*(set(b)for b in B if h in b)) for h in hs}
    odouble=set().union(*(set(sec(a,b))for block in B for a,b in itertools.combinations(block,2)))
    reserved={h:set().union(*(set(sec(h,y))for y in K-covered[h])) for h in hs}
    O=odouble.union(*reserved.values())
    magic={t for t in K|{z}}|O
    for a,b in itertools.combinations(K|{z},2):magic.update(sec(a,b))
    zsec={t for y in K for t in sec(y,z)}
    incompatible={h:odouble.union(zsec,{z},*(reserved[g] for g in hs if h!=g)) for h in hs}
    pool=set()
    for a in rays:
        if a in magic or any(t in O for t in sec(a,z)):continue
        if any(t in incompatible[h] for h in hs for t in sec(a,h)):continue
        pool.add(a)
    def options(h,y,F):
        universe=(F|K)-covered[h];ans=set();seen=set()
        # Every quadrangle in a plane on h,y has one of these other short vertices.
        for a in sorted(universe-{y}):
            for u,w in itertools.product((int(h),int(minus[h])),(int(y),int(minus[y]))):
                b=int(canon[plus[plus[u,w],a]])
                if b<=a or b==y or b not in universe:continue
                Q=frozenset([h,y,a,b])
                if len(Q)!=4 or Q in seen:continue
                seen.add(Q)
                P=Q.union(*(sec(t,k) for t,k in itertools.combinations(Q,2)))
                if len(P)!=13 or P&incompatible[h] or ((K|{z})&P)-Q:continue
                if any(t in P for k in Q-{h} for c in [z,*[r for r in hs if r!=h]] for t in sec(c,k)):continue
                ans.add(Q)
        return ans
    assert p in K-covered[hs[hidx]]
    raw=options(hs[hidx],p,pool)
    if not raw:return lab,hidx,p,0,0,[]
    # Propagation is needed for the ten cases whose initial minimum is one.
    # A new positive mark must connect to every maximum.
    history=[];remaining=pool
    while True:
        doomed={u for u in remaining if any(not options(h,u,remaining) for h in hs)}
        if not doomed:break
        history.append(sorted(doomed))
        remaining=remaining-doomed
        for h in hs:
            for k in sorted(K-covered[h]):
                if not options(h,k,remaining):
                    return lab,hs.index(h),k,len(raw),len(history),history
    raise ValueError(('no empty edge',lab,hidx,p,len(raw)))
def main():
    rows=Path('all-pivot-boards.tsv').read_text().splitlines()
    direct=[list(map(int,s.split())) for s in Path('direct-stars.tsv').read_text().splitlines()]
    lo=int(sys.argv[1])if len(sys.argv)>1 else 0;hi=int(sys.argv[2])if len(sys.argv)>2 else len(rows)
    where=Path(sys.argv[3])if len(sys.argv)>3 else Path('independent-local.jsonl')
    with where.open('w')as out:
        for i in range(lo,hi):
            v=direct[i];assert v[0]==i
            receipt=run(rows[i],v[4:6]);print(json.dumps(receipt,separators=(',',':')),file=out,flush=True)
if __name__=='__main__':main()
