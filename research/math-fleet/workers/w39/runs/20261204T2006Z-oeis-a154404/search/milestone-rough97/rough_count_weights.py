"""Construct integer-weight union bounds for small-prime covers of Fibonacci–Catalan shifts."""
import argparse
import json
from math import ceil
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from sympy import factorint, primerange
from verify_candidate import sums


def build(nmin,mod,res,limit,scale):
    base=list(factorint(mod))
    shifts=[x for x in sums(nmin) if all(x%p!=res%p for p in base)]
    ps=[p for p in primerange(2,limit+1) if p not in base]
    rows=[];cols=[];data=[]
    count=0
    for j,p in enumerate(ps):
        for i,x in enumerate(shifts):
            rows.append(count+x%p);cols.append(i);data.append(1)
        for r in range(p):
            rows.append(count+r);cols.append(len(shifts)+j);data.append(-1)
        count+=p
    nvars=len(shifts)+len(ps)
    A=coo_matrix((data,(rows,cols)),shape=(count,nvars)).tocsc()
    eq=coo_matrix(([1]*len(shifts),([0]*len(shifts),range(len(shifts)))),shape=(1,nvars)).tocsc()
    out=linprog([-1]*len(shifts)+[1]*len(ps),A_ub=A,b_ub=np.zeros(count),
                bounds=[(0,1)]*len(shifts)+[(0,None)]*len(ps),method='highs')
    if not out.success:raise ValueError(out.message)
    weights=[(x,int(round(scale*w))) for x,w in zip(shifts,out.x) if w>0 and round(scale*w)>0]
    return {'method':'bounded-individual-weights','nmin':nmin,'modulus':mod,'residue':res,'prime_limit':limit,'weights':weights}

def audit(cert):
    nmin,mod,res,limit=(cert[k] for k in ['nmin','modulus','residue','prime_limit'])
    if nmin<5 or mod<1 or not 0<=res<mod or limit<2:raise ValueError('invalid parameters')
    base=list(factorint(mod))
    shifts=set(sums(nmin))
    weights=cert['weights']
    if len({x for x,_ in weights})!=len(weights):raise ValueError('duplicate shift')
    if not all(x in shifts and type(w) is int and w>0 and all(x%p!=res%p for p in base) for x,w in weights):
        raise ValueError('invalid index, weight or fixed-prime residue')
    maxima=[]
    for p in primerange(2,limit+1):
        if p in base:continue
        groups=[0]*p
        for x,w in weights:groups[x%p]+=w
        maxima.append([int(p),max(groups)])
    mass=sum(w for x,w in weights)
    bound=sum(m for p,m in maxima)
    maxweight=max((w for x,w in weights),default=1)
    return {'nmin':nmin,'modulus':mod,'residue':res,'prime_limit':limit,'positive_weight_offsets':len(weights),'total_weight':mass,'maximum_single_weight':maxweight,'sum_maximum_residue_weights':bound,'weight_margin':mass-bound,'distinct_rough_shifts_lower_bound':max(0,(mass-bound+maxweight-1)//maxweight),'prime_maxima':maxima}

if __name__=='__main__':
    import sys
    if sys.argv[1]=='audit':print(json.dumps(audit(json.loads(Path(sys.argv[2]).read_text()))))
    else:
        nmin,mod,res,limit=map(int,sys.argv[1:5])
        cert=build(nmin,mod,res,limit,10**9)
        Path(sys.argv[5]).write_text(json.dumps(cert,separators=(',',':'))+'\n')
        print(json.dumps(audit(cert)))
