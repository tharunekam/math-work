"""Construct and exactly certify a hyperplane routing tree to the 190 simplices.

Every leaf proves each of its nine barycentric inequalities using only
nonnegative rational combinations of the base and chosen branch inequalities.
Consequently the certificate, when complete, is independent of Qhull output.
"""
from fractions import Fraction as F
from functools import lru_cache,reduce
from math import gcd,lcm
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from poly import vertices,C

P=Path(__file__).parent
V=np.array([[int(30*x) for x in v] for v in vertices()],dtype=int)
S=json.loads((P/'triangle-discovery.json').read_text())['simplices']

def primitive(vals):
    vals=[F(a) for a in vals];d=lcm(*(a.denominator for a in vals))
    ts=[int(a*d) for a in vals]
    g=reduce(gcd,ts);return tuple(v//abs(g) for v in ts)
def hyper(h):
    return h if next(x for x in h if x)!=-abs(next(x for x in h if x)) else tuple(-z for z in h)
barys=[]
for s in S:
    M=sp.Matrix(V[s]).T.inv()
    barys.append(tuple(primitive(M.row(i)) for i in range(9)))
hs=sorted({hyper(h) for b in barys for h in b})
vals=np.array(hs)@V.T
pos=np.array([[max(v[s])>0 for s in S] for v in vals])
neg=np.array([[min(v[s])<0 for s in S] for v in vals])
base=[tuple(map(int,c)) for c in C]
nodes=[];leaves=[];maxdepth=0
rng=np.random.default_rng(170)
while True:
    ref=rng.integers(1,100,size=len(V)) @ V
    if min(np.array(base)@ref)>0 and min(abs(np.array(hs)@ref))>0:break

def zero_combination(rows):
    r=linprog(np.ones(len(rows)),A_eq=np.vstack([np.array(rows).T,np.ones(len(rows))]),
        b_eq=[0]*9+[1],bounds=(0,None))
    if not r.success:return None
    y=[F(float(x)).limit_denominator(1000000) for x in r.x]
    assert sum(y)==1 and min(y)>=0
    assert all(sum(c*row[k] for c,row in zip(y,rows))==0 for k in range(9))
    return [(i,v.numerator,v.denominator) for i,v in enumerate(y) if v]



def farkas(target,rows):
    try:
        return [(rows.index(tuple(target)),1,1)]
    except ValueError:pass
    r=linprog(np.ones(len(rows)),A_eq=np.array(rows).T,b_eq=target,bounds=(0,None))
    if not r.success:return None
    sel=[(i,F(float(v)).limit_denominator(1000000)) for i,v in enumerate(r.x) if v>1e-8]
    if any(sum(y*rows[i][k] for i,y in sel)!=target[k] for k in range(9)):
        raise ValueError('inexact dual')
    return [(i,v.numerator,v.denominator) for i,v in sel]

def route(cand,trail):
    global maxdepth
    maxdepth=max(len(trail),maxdepth)
    if len(cand)<=1:
        rows=base+[tuple(sign*a for a in hs[i]) for i,sign in trail]
        targets=barys[cand[0]] if cand else [(-1,)*9]
        duals=[farkas(t,rows) for t in targets]
        if any(x is None for x in duals):
            # A full-dimensional simplex can be discarded by a strict-side
            # test while containing the entire boundary of this closed cell.
            for alt,B in enumerate(barys):
                alt_duals=[]
                for form in B:
                    dual=farkas(form,rows)
                    if dual is None:break
                    alt_duals.append(dual)
                if len(alt_duals)==9:
                    n=len(leaves);leaves.append({'simplex':alt,'trail':trail,'duals':alt_duals})
                    return -n-1
            zero=zero_combination(rows)
            if zero is None:
                idx=[j for j,x in enumerate(duals) if x is None]
                raise ValueError(('incomplete leaf',cand,trail,idx))
            n=len(leaves);leaves.append({'simplex':None,'trail':trail,'zero':zero})
            return -n-1
        n=len(leaves);leaves.append({'simplex':int(cand[0]) if cand else None,'trail':trail,'duals':duals})
        return -n-1
    p=pos[:,cand].sum(axis=1);n=neg[:,cand].sum(axis=1)
    picks=[i for i in range(len(hs)) if n[i] and p[i] and max(n[i],p[i])<len(cand)]
    if not picks:
        rows=base+[tuple(sign*a for a in hs[i]) for i,sign in trail]
        zero=zero_combination(rows)
        if zero is None:raise ValueError(('no separating facet',cand,trail))
        n=len(leaves);leaves.append({'simplex':None,'trail':trail,'zero':zero})
        return -n-1
    i=min(picks,key=lambda j:(max(p[j],n[j]),p[j]+n[j],sum(abs(x) for x in hs[j])))
    ind=len(nodes);nodes.append(None)
    y=route([k for k in cand if pos[i,k]],trail+[(i,1)])
    n=route([k for k in cand if neg[i,k]],trail+[(i,-1)])
    nodes[ind]=[i,y,n];return ind

if __name__=='__main__':
    print('simplices',len(S),'hyperplanes',len(hs),flush=True)
    root=route(list(range(len(S))),[])
    print('nodes',len(nodes),'leaves',len(leaves),'depth',maxdepth,flush=True)
    (P/'router-certificate.json').write_text(json.dumps({
        'lex_reference':ref.tolist(),'base':base,'forms':hs,'simplices':S,'vertices_deci_thirds':V.tolist(),
        'barycentric_halfspaces':barys,'root':root,'nodes':nodes,'leaves':leaves},separators=(',',':')))
