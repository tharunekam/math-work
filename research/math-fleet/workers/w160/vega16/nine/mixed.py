"""Column generation for mixtures of interpolation policies on a rational simplex."""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from interpolate import H,G,V


def mix(ids, rounds=100, seed=0):
    rng=np.random.default_rng(seed);n=len(ids)
    pairs=list(combinations(range(n),2))
    C={(i,j):H[ids[i]]@G@H[ids[j]].T for i,j in pairs}
    C.update({(j,i):a.T for (i,j),a in list(C.items())})
    d=np.ones(len(pairs))/len(pairs);records={};warm=None
    for rr in range(rounds):
        mult=d.copy()
        if rr%5==0:mult=.15*rng.dirichlet(np.ones(len(pairs))*.25)+.85*mult
        D=np.zeros((n,n))
        for w,(i,j) in zip(mult,pairs):D[i,j]=D[j,i]=w
        for trial in range(6):
            p=[int(rng.integers(len(H[k]))) for k in ids] if trial or warm is None else warm.copy()
            for _ in range(12):
                changed=False
                for i in rng.permutation(n):
                    ct=sum((D[i,j]*C[i,j][:,p[j]] for j in range(n) if i!=j))
                    best=np.flatnonzero(ct<=ct.min()+1e-8)
                    v=p[i] if p[i] in best else int(rng.choice(best))
                    changed |= v!=p[i];p[i]=v
                if not changed:break
            rec=tuple(int(C[i,j][p[i],p[j]]) for i,j in pairs)
            records[rec]=p
            if trial==0:warm=p
        A=np.array(list(records)).T
        c=np.r_[np.zeros(len(records)),1.]
        lp=linprog(c,A_ub=np.c_[A,-np.ones(len(pairs))],b_ub=np.zeros(len(pairs)),
                  A_eq=[np.r_[np.ones(len(records)),0.]],b_eq=[1.],bounds=(0,None))
        d=-lp.ineqlin.marginals
        if lp.fun<=36+1e-7:
            pol=[(F(float(w)).limit_denominator(1000000),vals,p) for w,(vals,p) in zip(lp.x,list(records.items())) if w>1e-9]
            if sum(k for k,_,_ in pol)!=1:continue
            if any(sum(k*v[j] for k,v,p in pol)>36 for j in range(len(pairs))):continue
            return {'max_cost':lp.fun,'steps':rr+1,'policies':[(str(k),p) for k,v,p in pol]}
    return {'max_cost':lp.fun,'steps':rounds,'dual_indices':[list(pairs[i])+[round(w,5)] for i,w in enumerate(d) if w>1e-7]}

if __name__=='__main__':
    from pathlib import Path
    import json
    ss=json.loads(Path(__file__).with_name('triangle-discovery.json').read_text())['simplices']
    for s in ss[:10]:
        r=mix(s,35)
        print(s,r['max_cost'],r['steps'],len(r.get('policies',[])),r.get('dual_indices',[])[:3],flush=True)
