"""Exact path-charge caps with bounded successor lookahead. Exploratory."""
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import json,time
import singleton_half_search as sh
from audit_linear_caps import S,cd,bound_product,prime_floor
import generate_subtrees as g

@lru_cache(None)
def relevant(r,k):
    # Each retained multiplier could be prime; all omitted earlier multipliers
    # have a sound compositeness test. Allow every later parent via a coarse cap.
    start=1;out=[]
    for _candidate in range(k):
        for _scan in range(40):
            v=2*start*r-1
            if v>=2**50 or not g.composite(v):break
            start+=1
        out.append(2*start*r-1);start+=1
    return tuple(out),2*start*r-1
def coarse(r):return F(r+1,r-1)
@lru_cache(None)
def charge(r,depth,k):
    if not depth:return coarse(r)
    candidates,tail=relevant(r,k)
    return F(r+1,r)*max([coarse(tail)]+[charge(t,depth-1,k) for t in candidates])
@lru_cache(None)
def pr(r,depth,k):
    c=charge(r,depth,k);return cd(S*c.numerator,c.denominator)
@lru_cache(None)
def pur(N,depth,k):
    return cd(bound_product(pr(2**a-1,depth,k) for a in (2,3,5,7,13,17,19,31) if N<=2**a-1)*cd(S*2**59,2**59-1),S)
def cap(state,n,d,depth,k):
    ps,v,N=state;m=min(ps,default=1)
    w=(max(pr(prime_floor(q,N),depth,k),S+cd(S,max(N,2*q*m-1)-1)) for q in ps)
    return cd(bound_product(w)*pur(N,depth,k),S)*d<S*n
def run(label,depth,k):
    shape=Counter();stats=sh.Stats()
    def dfs(s,path):
        n,d=sh.ratio(s);shape['max_depth']=max(shape['max_depth'],path)
        if cap(s,n,d,depth,k):shape['leaves']+=1;return
        children,reason=sh.children(s,n,d,stats);assert reason is None,reason
        shape['branches']+=1
        for _,t in children:dfs(t,path+1)
    ts=time.monotonic();dfs(sh.ROOTS[label][1],0);shape['nodes']=shape['leaves']+shape['branches']
    return dict(root=label,lookahead=depth,parent_width=k,shape=dict(shape),seconds=round(time.monotonic()-ts,3))
if __name__=='__main__':
    results=[]
    for depth,k in [(1,1),(2,1),(3,1),(2,2),(3,2)]:
        for label in sh.ROOTS:
            row=run(label,depth,k);results.append(row);print(json.dumps(row),flush=True)
    (Path(__file__).resolve().parent/'threshold-search'/'deep-charge-audit.json').write_text(json.dumps(results,indent=2)+'\n')
