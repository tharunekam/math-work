"""Search rational mixtures of sparse half-selectors on all simplices.

Discovery uses floating-point LP. Every emitted mixture rechecks all 45
bilinear coefficients over exact rational numbers, including its diagonal.
A midpoint split preserves the simplex including its boundary.
"""
import json
import os
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import sympy as sp

ROOT=Path(__file__).parent
DATA=Path(os.environ.get("W160_RESULT","nine-result"))
SCALE=1920
BOUND=SCALE*SCALE//25
E=((0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,8),(3,4),(3,5),(3,8),(4,7),(5,6))
G=np.zeros((9,9),dtype=np.int64)
for x,y in E:G[x,y]=G[y,x]=1
PAIRS=list(combinations_with_replacement(range(9),2))

@lru_cache(maxsize=400)
def halves(point,wide):
    out=set()
    for m in range(512):
        q=[w if m>>i&1 else 0 for i,w in enumerate(point)]
        r=SCALE//2-sum(q)
        if r<0:continue
        for i,w in enumerate(point):
            if not m>>i&1 and r<=w:
                y=q.copy();y[i]=r;out.add(tuple(y))
    h=np.array(sorted(out),dtype=np.int64)
    cost=np.sum((h@G)*h,axis=1)
    limit=BOUND if not wide or cost.min()==BOUND else 3*BOUND//2
    good=h[cost<=limit]
    if not len(good):raise ValueError(("no sparse half at point",point))
    return good

def rational_weights(A,w):
    use=np.flatnonzero(w>1e-9);M=A[:,use]
    approx=w[use]
    def check(p):
        return sum(p)==1 and min(p)>0 and all(sum(Fraction(int(v))*a for v,a in zip(row,p))<=BOUND for row in M)
    p=[Fraction(float(z)).limit_denominator(1000000) for z in approx]
    if check(p):return use,p
    active=np.flatnonzero(abs(M@approx-BOUND)<1e-4)
    eq=sp.Matrix(np.vstack([np.ones(len(use),dtype=int),M[active]]))
    rows=eq.T.rref()[1]
    if len(rows)!=len(use):return None
    rhs=sp.Matrix([1]+[BOUND]*len(active))
    p=list(map(Fraction,eq[list(rows),:].inv()*rhs[list(rows),:]))
    return (use,p) if check(p) else None

def mixture(points,seed,wide,rounds):
    rng=np.random.default_rng(seed)
    H=[halves(p,wide) for p in points]
    cross={(i,j):H[i]@G@H[j].T for i,j in PAIRS}
    cross.update({(j,i):c.T for (i,j),c in list(cross.items()) if i!=j})
    diag=[np.diag(cross[i,i]).copy() for i in range(9)]
    weights=np.ones(len(PAIRS))/len(PAIRS)
    records={};warm=None
    for it in range(rounds):
        obj=weights if it%5 else .92*weights+.08*rng.dirichlet(np.full(len(PAIRS),.25))
        D=np.zeros((9,9))
        for v,(i,j) in zip(obj,PAIRS):D[i,j]=D[j,i]=v
        for trial in range(5):
            sel=warm.copy() if warm is not None and trial==0 else [int(rng.integers(len(h))) for h in H]
            for _ in range(15):
                moved=False
                for i in rng.permutation(9):
                    cost=D[i,i]*diag[i]+sum(D[i,j]*cross[i,j][:,sel[j]] for j in range(9) if i!=j)
                    best=np.flatnonzero(cost<=cost.min()+1e-7)
                    nxt=sel[i] if sel[i] in best else int(rng.choice(best))
                    moved|=nxt!=sel[i];sel[i]=nxt
                if not moved:break
            records[tuple(int(cross[i,j][sel[i],sel[j]]) for i,j in PAIRS)]=sel
            if not trial:warm=sel
        A=np.array(list(records),dtype=np.int64).T
        lp=linprog(np.r_[np.zeros(len(records)),1.],A_ub=np.c_[A,-np.ones(len(PAIRS))],b_ub=np.zeros(len(PAIRS)),
            A_eq=[np.r_[np.ones(len(records)),0.]],b_eq=[1.],bounds=(0,None))
        if not lp.success:raise RuntimeError(lp.message)
        weights=-lp.ineqlin.marginals
        if lp.fun<=BOUND+1e-5:
            rat=rational_weights(A,lp.x[:-1])
            if rat is not None:
                ids,p=rat;cols=list(records.values())
                return {"policies":[[str(beta),[H[i][k].tolist() for i,k in enumerate(cols[j])]] for j,beta in zip(ids,p)]}
    _,edge=max((v,(i,j)) for v,(i,j) in zip(weights,PAIRS) if i!=j)
    return {"edge":list(edge),"heuristic_bound":lp.fun}

def refine(points,level,seed):
    r=mixture(points,seed,level>0,55 if level<3 else 100)
    if "policies" in r:return r
    if level>=6:return {"unresolved":r}
    i,j=r["edge"];mid=tuple((u+v)//2 for u,v in zip(points[i],points[j]))
    assert all(2*x==u+v for x,u,v in zip(mid,points[i],points[j]))
    left=points.copy();right=points.copy()
    left[j]=mid;right[i]=mid
    return {"edge":[i,j],"children":[refine(left,level+1,seed+37),refine(right,level+1,seed+71)]}

def solve(args):
    j,points=args;dest=DATA/f"cell-{j}.json"
    result=refine(points,0,13007+j)
    temp=dest.with_suffix(".tmp");temp.write_text(json.dumps(result,separators=(",",":")));temp.replace(dest)
    return j,"unresolved" not in json.dumps(result)

if __name__=="__main__":
    faces=json.loads((DATA/"face-certificate.json").read_text());DATA.mkdir(exist_ok=True)
    points=faces["vertices_deci_thirds"];tasks=[(j,[tuple(x*(SCALE//30) for x in points[i]) for i in s]) for j,s in enumerate(faces["simplices"])]
    with Pool(2) as pool:
        for j,ok in pool.imap_unordered(solve,tasks):print(j,ok,flush=True)
