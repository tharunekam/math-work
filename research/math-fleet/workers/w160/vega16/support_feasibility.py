"""Classify remaining supports by exact linear-feasibility witnesses or duals."""
from fractions import Fraction as F
from pathlib import Path
import json
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from model import vertices,ALL
from independent_pairs import maximal_sets

def frac(v):return F(float(v)).limit_denominator(10**6)

def run():
    here=Path(__file__).parent
    maps=[s['mask'] for s in json.loads((here/'support-homomorphisms.json').read_text())['maximal_homomorphic_masks']]
    pairs=[(1<<i)|(1<<j) for i,j in ((8,9),(11,12),(9,14),(12,15))]
    counts=Counter();dual_classes={};duals=[];examples=[]
    for m in range(ALL+1):
        if not m&255 or not all(p&m for p in pairs) or any(m&H==m for H in maps):continue
        v=list(vertices(m));n=len(v)
        A=[];b=[]
        for I in maximal_sets():A.append([int(I>>i&1) for i in v]+[1]);b.append(F(2,5))
        A.append([-int(i<8) for i in v]+[1]);b.append(F(-1,2))
        A.append([int(i in (8,10,12,15))-int(i in (9,11,13,14)) for i in v]+[0]);b.append(F(0))
        for i in v:A.append([-int(i==j) for j in v]+[1]);b.append(F(0))
        aeq=[1]*n+[0]
        sol=linprog([0]*n+[-1],A_ub=A,b_ub=list(map(float,b)),A_eq=[aeq],b_eq=[1],
                    bounds=[(0,None)]*n+[(None,None)])
        assert sol.success,(m,sol.message)
        if sol.x[-1]>1e-8:
            x=list(map(frac,sol.x))
            assert sum(x[:-1])==1 and min(x)>0
            assert all(sum(ai*xi for ai,xi in zip(row,x))<=bb for row,bb in zip(A,b))
            counts['strictly_feasible']+=1
            if len(examples)<3:examples.append({'mask':m,'state':list(map(str,x))})
            continue
        y=[-frac(z) for z in sol.ineqlin.marginals];beta=-frac(sol.eqlin.marginals[0])
        assert min(y)>=0
        for j in range(n):
            assert sum(row[j]*a for row,a in zip(A,y))+beta>=0
        assert sum(row[-1]*a for row,a in zip(A,y))==1
        assert sum(t*k for t,k in zip(b,y))+beta<=0
        counts['certified_linear_infeasible']+=1
        key=(tuple((k,str(yy)) for k,yy in enumerate(y[:32]) if yy),str(beta),
              tuple((i,str(yy)) for i,yy in zip(v,y[32:]) if yy))
        num=dual_classes.setdefault(key,len(dual_classes))
        duals.append([m,num])
    return {'counts':dict(counts),'example_positive_margin_points':examples,
            'dual_certificates':[d for d,k in sorted(dual_classes.items(),key=lambda q:q[1])],
            'rejected_supports_and_dual_indices':duals}

if __name__=='__main__':print(json.dumps(run(),indent=2))
