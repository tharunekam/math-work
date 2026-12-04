"""Exact upper-strip column transfer with optional holes counted in the state."""
from functools import lru_cache
from pathlib import Path
import sys,json,time
from row_mdd import Relation

def run(h,B,frontiers=False):
    d=Relation(h);start=time.monotonic()
    @lru_cache(None)
    def image(src,q,budget):
        if not src or not q:return (0,)*(budget+1)
        if src==1:return (int(q&1!=0),)+(0,)*budget
        level=d.level[src];inside=level>2
        outs=[[0]*4 for _ in range(budget+1)]
        for digit,sub in enumerate(d.nodes[src]):
            if not sub:continue
            for wanted in ([1,0] if inside else [2]):
                cost=int(wanted==0)
                if cost>budget:continue
                for new,nextq in d.local(q,inside,wanted,digit):
                    child=image(sub,nextq,budget-cost)
                    for used,root in enumerate(child):
                        if root:
                            quad=outs[cost+used]
                            quad[new]=d.union(quad[new],root)
        return tuple(d.mk(level,tuple(x)) for x in outs)
    F=[d.zero]+[0]*B;full=[F];hist=[]
    for col in range(16):
        new=[0]*(B+1)
        for used,src in enumerate(F):
            if not src:continue
            for plus,root in enumerate(image(src,1,B-used)):
                new[used+plus]=d.union(new[used+plus],root)
        F=new;full.append(F);d.frontier_ids.update(F)
        hist.append(dict(columns=col+1,states=[d.count(i) for i in F],nodes=len(d.nodes)-2,
                         subproblems=image.cache_info().currsize,seconds=round(time.monotonic()-start,3)))
        print(json.dumps(hist[-1]),flush=True)
    if frontiers:
        return d, full, hist
    @lru_cache(None)
    def minholes(a,b):
        if a==0 or b==0:return 100
        if a==1:return 0 if b==1 else 100
        lev=d.level[a];v=100
        for i,l in enumerate(d.nodes[a]):
            if not l:continue
            for j,r in enumerate(d.nodes[b]):
                if not r:continue
                inv=((j&1)<<1)+(j>>1)
                if i&inv:continue
                cost=2-(i|inv).bit_count() if lev>2 else 0
                v=min(v,cost+minholes(l,r))
        return v
    matrix=[[minholes(a,b) for b in full[15]] for a in full[16]]
    minimum=min(i+j+matrix[i][j] for i in range(B+1) for j in range(B+1))
    report=dict(height=h,budget_per_half=B,min_total=minimum,half_seam_costs=matrix,history=hist,
                joins=minholes.cache_info().currsize,image=image.cache_info().currsize,**d.stats())
    return report
if __name__=='__main__':
    h=int(sys.argv[1]);b=int(sys.argv[2]);out=Path(sys.argv[3])
    r=run(h,b);out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='history'}))
