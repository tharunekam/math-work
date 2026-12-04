"""Exclude bad hole pairs by eight occupancy-only constraints on the weighted finite chart."""
from collections import defaultdict
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
import json,zlib,sys,time
from row_mdd import Relation
from plane_codec import planes
TRANSVERSALS=[tuple(sorted((*a,b,c))) for a,b,c in product(((0,),(2,32)),(3,50),(35,48))]
def actual_cases():
    wanted={(0,2),(0,32),(3,50),(35,48)}
    good={x for x in combinations(range(256),2) if all(set(x)&set(t) for t in TRANSVERSALS)}
    assert good==wanted
def engine(d):
    @lru_cache(None)
    def image(src,q,B,forced):
        if not src or not q:return (0,)*(B+1)
        if src==1:return (int(q&1!=0),)+(0,)*B
        lev=d.level[src];inside=lev>2;ans=[[0]*4 for _ in range(B+1)]
        for i,sc in enumerate(d.nodes[src]):
            if not sc:continue
            for desired in ((1,0) if inside else (2,)):
                add=int(desired==0)
                if add and (B==0 or forced%2):continue
                for od,nq in d.local(q,inside,desired,i):
                    result=image(sc,nq,B-add,forced//2)
                    for used,r in enumerate(result):
                        if r:
                            group=ans[add+used];group[od]=d.union(group[od],r)
        return tuple(d.mk(lev,tuple(k)) for k in ans)
    def nextcol(old,mask):
        fresh=[0]*3
        for j,source in enumerate(old):
            if not source:continue
            for k,root in enumerate(image(source,1,2-j,mask)):
                fresh[j+k]=d.union(fresh[j+k],root)
        return fresh
    return nextcol
def trial(d,step,T,h,limit):
    blank=1
    for i in range(1,h+3):blank=d.mk(i,(blank,0,0,0))
    seq=[[blank,0,0]]
    for c in range(limit):
        mask=sum(1<<(x//16) for x in T if x//16<h and x%16==c)
        seq.append(step(seq[-1],mask))
        if not any(seq[-1]):break
    return seq
def main():
    out=Path(sys.argv[1]);actual_cases();start=time.monotonic()
    d=Relation(1);d.frontier_ids={0};step=engine(d);choices=[]
    for T in TRANSVERSALS:
        stats=[]
        for h in range(4,15):
            seq=trial(d,step,T,h,14)
            if any(seq[-1]):continue
            w=len(seq)-1
            d.frontier_ids={r for f in seq for r in f}
            stats.append((len(d.retained()),h*w,h,w))
        assert stats
        _,_,h,w=min(stats);choices.append((T,h,w))
    # Construct one interleaved table for the eight minimally measured cases.
    d=Relation(1);step=engine(d);roots=[];layouts=[]
    for T,h,w in choices:
        seq=trial(d,step,T,h,w);assert len(seq)==w+1 and not any(seq[-1])
        layouts.append(dict(forced=T,height=h,width=w));roots.extend(r for f in seq for r in f)
    d.frontier_ids=set(roots);keep=[0,1]+d.retained();idx={k:i for i,k in enumerate(keep)}
    nodes=[None,None]+[tuple(idx[x] for x in d.nodes[k]) for k in keep[2:]]
    lev=[d.level[k] for k in keep];raw=planes(nodes,lev,[idx[r] for r in roots],'plane')
    enc=zlib.compress(raw,9);(out.parent/'forced-corner.pln.zlib').write_bytes(enc)
    data=dict(layouts=layouts,nodes=len(keep)-2,roots=len(roots),raw=len(raw),compressed=len(enc),
              seconds=time.monotonic()-start)
    out.write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))
if __name__=='__main__':main()
