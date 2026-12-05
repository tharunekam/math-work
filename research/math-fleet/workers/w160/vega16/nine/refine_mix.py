"""Verify rational interpolation after stellar edge subdivisions of a simplex."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from poly import N,EDGES,vs,MASK

SCALE=480
BOUND=SCALE*SCALE//25
G=np.zeros((N,N),dtype=int)
for i,j in EDGES:G[i,j]=G[j,i]=1

@lru_cache(maxsize=384)
def candidates(weights,wide=False):
    v=list(weights);aa=[]
    for mask in range(1<<N):
        x=[v[j] if mask>>j&1 else 0 for j in range(N)]
        r=SCALE//2-sum(x)
        if r<0:continue
        for j in vs(MASK^mask):
            if r<=v[j]:
                y=x.copy();y[j]=r;aa.append(tuple(y))
    aa=np.array(sorted(set(aa)),dtype=int)
    q=np.sum((aa@G)*aa,axis=1)
    cutoff=BOUND if min(q)==BOUND or not wide else 3*BOUND//2
    return aa[q<=cutoff]

def mixture(points,rounds=75,seed=0,wide=False):
    rng=np.random.default_rng(seed);h=[candidates(p,wide) for p in points]
    n=len(h);pairs=list(combinations_with_replacement(range(n),2))
    C={(i,j):h[i]@G@h[j].T for i,j in pairs}
    C.update({(j,i):a.T for (i,j),a in list(C.items()) if i!=j})
    diag=[np.diag(C[i,i]).copy() for i in range(n)]
    mult=np.ones(len(pairs))/len(pairs);cols={};warm=None
    for rr in range(rounds):
        D=np.zeros((n,n));mix=mult if rr%5 else .92*mult+.08*rng.dirichlet(np.ones(len(pairs))*.25)
        for val,(i,j) in zip(mix,pairs):D[i,j]=D[j,i]=val
        for trial in range(5):
            p=[int(rng.integers(len(h[i]))) for i in range(n)] if trial or warm is None else warm.copy()
            for _ in range(15):
                changed=False
                for i in rng.permutation(n):
                    scores=D[i,i]*diag[i]+sum(D[i,j]*C[i,j][:,p[j]] for j in range(n) if i!=j)
                    bs=np.flatnonzero(scores<=scores.min()+1e-7)
                    v=p[i] if p[i] in bs else int(rng.choice(bs));changed|=p[i]!=v;p[i]=v
                if not changed:break
            key=tuple(int(C[i,j][p[i],p[j]]) for i,j in pairs)
            cols[key]=p
            if trial==0:warm=p
        A=np.array(list(cols)).T
        c=np.r_[np.zeros(len(cols)),1.]
        lp=linprog(c,A_ub=np.c_[A,-np.ones(len(pairs))],b_ub=np.zeros(len(pairs)),
          A_eq=[np.r_[np.ones(len(cols)),0]],b_eq=[1.],bounds=(0,None))
        mult=-lp.ineqlin.marginals
        if lp.fun<=BOUND+1e-6:
            ids=np.flatnonzero(lp.x[:-1]>1e-9);pc=lp.x[ids]
            prob=[F(float(x)).limit_denominator(1000000) for x in pc]
            def valid(pp):return sum(pp)==1 and min(pp)>=0 and all(sum(a*p for a,p in zip(row,pp))<=BOUND for row in A[:,ids])
            if not valid(prob):
                import sympy as sp
                SM=A[:,ids]
                active=np.flatnonzero(abs(SM@pc-BOUND)<1e-5)
                eq=sp.Matrix(np.vstack([np.ones(len(ids),dtype=int),SM[active]]))
                rows=eq.T.rref()[1]
                if len(rows)==len(ids):
                    rhs=sp.Matrix([1]+[BOUND]*len(active))
                    prob=list(map(F,eq[list(rows),:].inv()*rhs[list(rows),:]))
            if not valid(prob):continue
            sol=[list(cols.values())[i] for i in ids]
            return {'policies':[(str(p),[h[j][k].tolist() for j,k in enumerate(pol)]) for p,pol in zip(prob,sol)],
                    'steps':rr+1}
    weighted=[(z,ij) for z,ij in zip(mult,pairs) if ij[0]!=ij[1]]
    return {'max_cost':lp.fun,'edge':list(max(weighted)[1])}

def refine(points,depth=0,budget=55,seed=0):
    r=mixture(points,budget,seed,wide=depth>0)
    if 'policies' in r:return r
    if depth>=4:return r
    i,j=r['edge'];a,b=points[i],points[j]
    mid=tuple((x+y)//2 for x,y in zip(a,b))
    assert all(2*v==x+y for v,x,y in zip(mid,a,b))
    ps=list(points);ps[j]=mid
    l=refine(ps,depth+1,budget,seed+17)
    ps=list(points);ps[i]=mid
    rr=refine(ps,depth+1,budget,seed+29)
    return {'edge':[i,j],'children':[l,rr]}

if __name__=='__main__':
    import json
    from pathlib import Path
    p=Path(__file__).parent
    d=json.loads((p/'router-certificate.json').read_text())
    s=d['simplices'][31]; pts=[tuple(16*v for v in d['vertices_deci_thirds'][i]) for i in s]
    result=refine(pts,budget=45)
    def stats(r):
      if 'children' in r:return sum((stats(t) for t in r['children']),np.zeros(3,dtype=int))
      return np.array([1, int('policies' in r), len(r.get('policies',[]))])
    print(stats(result),flush=True);(p/'cell31-refinement.json').write_text(json.dumps(result,separators=(',',':')))
