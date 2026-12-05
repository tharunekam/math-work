"""Extend measured distributions across a common facet by an exact transportation LP."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from endpoint import P,D,H,cost
from mixtures import CELLS,replay

def extend(src,dst,choices):
    common=sorted(set(src)&set(dst))
    if len(common)!=len(src)-1 or len(common)!=len(dst)-1:return None
    new=next(i for i in dst if i not in common)
    fixed=defaultdict(int)
    for weight,p in choices:fixed[tuple(p[src.index(j)] for j in common)]+=weight
    ps=list(fixed);den=sum(fixed.values())
    probs=[Fraction(fixed[p],den) for p in ps]
    n=len(H[new]);m=len(ps);k=m*n
    eq=np.zeros((m,k+1))
    bounds=np.zeros((len(common),k+1));bounds[:,-1]=-1
    for i,p in enumerate(ps):
        eq[i,i*n:(i+1)*n]=1
        for j,old in enumerate(common):bounds[j,i*n:(i+1)*n]=cost(old,new)[p[j]]/(D*D/25)
    sol=linprog(np.r_[np.zeros(k),1],A_ub=bounds,b_ub=np.zeros(len(common)),A_eq=eq,b_eq=list(map(float,probs)),bounds=(0,None))
    if not sol.success or sol.fun>1+1e-9:return None
    idx=np.flatnonzero(sol.x[:-1]>1e-9)
    frac=[Fraction(float(sol.x[t])).limit_denominator(10**7) for t in idx]
    for a in range(m):
        subset=[i for i,t in enumerate(idx) if t//n==a]
        if not subset:return None
        biggest=max(subset,key=frac.__getitem__)
        frac[biggest]+=probs[a]-sum(frac[i] for i in subset)
    if min(frac)<=0:return None
    common_index={v:i for i,v in enumerate(common)}
    out=[]
    for t,f in zip(idx,frac):
        p=ps[t//n];h=int(t%n)
        out.append([f,[h if w==new else p[common_index[w]] for w in dst]])
    total=lcm(*(f.denominator for f,p in out))
    result=[[int(f*total),p] for f,p in out]
    if any(25*sum(q*int(cost(u,v)[p[i],p[j]]) for q,p in result)>D*D*total for i,u in enumerate(dst) for j,v in enumerate(dst) if i<=j):return None
    return result

def run(limit):
    pools={}
    for f in sorted(P.glob('mixed-*.json')):
        pools.update({int(s):r for s,r in json.loads(f.read_text()).items() if r})
    saved=P/'extended.json'
    if saved.exists():pools.update({int(s):r for s,r in json.loads(saved.read_text()).items()})
    old=set(pools);face=defaultdict(list)
    for i,cell in enumerate(CELLS):
        for common in combinations(sorted(cell),9):face[common].append(i)
    queue=list(sorted(pools));idx=0;steps=0;new={}
    while idx<len(queue) and steps<limit:
        sid=queue[idx];idx+=1
        for mask in combinations(CELLS[sid],9):
            for j in face[mask]:
                if j in pools:continue
                steps+=1
                r=extend(CELLS[sid],CELLS[j],pools[sid])
                if not r:continue
                replay(j,r)
                pools[j]=r;new[j]=r;queue.append(j)
        if len(new)%25==0 and new:
            print('queue',idx,steps,len(new),flush=True)
    previous=json.loads(saved.read_text()) if saved.exists() else {}
    previous.update({str(k):v for k,v in new.items()})
    saved.write_text(json.dumps(previous,separators=(',',':'))+'\n')
    print('tested',steps,'old',len(old),'new',len(new),'total',len(pools),flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
