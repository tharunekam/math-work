"""Ten-vertex certificate discovery using native pricing and exact rational acceptance."""
from ctypes import CDLL, POINTER, c_double, c_int, c_int32, c_uint64
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm
import json
import numpy as np
from scipy.optimize import linprog
from endpoint import P,D,V,N,E,G
from mixtures import CELLS

SCALE=15360
BOUND=SCALE*SCALE//25
PAIRS=list(combinations_with_replacement(range(N),2))
Pointer=POINTER(c_int32)
native=CDLL(str(P/'pricing.so')).price
native.argtypes=[c_int,POINTER(c_int),POINTER(Pointer),POINTER(c_double),c_uint64,c_int,POINTER(c_int),POINTER(c_int)]
native.restype=None
@lru_cache(maxsize=256)
def pool(w,wide):
    active=sum((v>0)<<i for i,v in enumerate(w));mask=active;halves=set()
    while True:
        t=[v if mask>>i&1 else 0 for i,v in enumerate(w)]
        need=SCALE//2-sum(t)
        if need==0:halves.add(tuple(t))
        elif need>0:
            for j,v in enumerate(w):
                if mask>>j&1 or v<need:continue
                t[j]=need;halves.add(tuple(t));t[j]=0
        if mask==0:break
        mask=(mask-1)&active
    x=np.asarray(sorted(halves),dtype=np.int64)
    costs=np.sum((x@G)*x,axis=1)
    cutoff=BOUND if not wide or min(costs)==BOUND else 3*BOUND//2
    x=x[costs<=cutoff]
    assert len(x)>0
    return x

def mixture(points,budget=100,seed=0,wide=True,runs=10):
    rng=np.random.default_rng(seed)
    pools=[pool(p,wide) for p in points];sizes=np.asarray([len(v) for v in pools],dtype=np.int32)
    blocks=[]
    for i in range(N):
        for j in range(N):
            mat=pools[i]@G@pools[j].T
            assert mat.max()<2**31
            blocks.append(np.ascontiguousarray(mat,dtype=np.int32))
    ptrs=(Pointer*(N*N))(*(a.ctypes.data_as(Pointer) for a in blocks))
    prices=np.full(len(PAIRS),1/len(PAIRS));columns={};warm=None
    for rr in range(budget):
        mult=prices if rr%5 else .9*prices+.1*rng.dirichlet(np.full(len(PAIRS),.25))
        dual=np.zeros((N,N))
        for z,(i,j) in zip(mult,PAIRS):dual[i,j]=dual[j,i]=z
        output=np.zeros((runs,N),dtype=np.int32)
        native(N,sizes.ctypes.data_as(POINTER(c_int)),ptrs,dual.ctypes.data_as(POINTER(c_double)),
               seed+3803*rr,runs,None if warm is None else warm.ctypes.data_as(POINTER(c_int)),
               output.ctypes.data_as(POINTER(c_int)))
        warm=output[0].copy()
        for p in output:
            vals=tuple(int(blocks[i*N+j][p[i],p[j]]) for i,j in PAIRS)
            columns[vals]=p.tolist()
        A=np.array(list(columns)).T;k=A.shape[1]
        conc=A/BOUND
        lp=linprog(np.r_[np.zeros(k),1.],A_ub=np.c_[conc,-np.ones(len(PAIRS))],b_ub=np.zeros(len(PAIRS)),
            A_eq=[np.r_[np.ones(k),0.]],b_eq=[1.],bounds=(0,None))
        if not lp.success:raise RuntimeError(lp.message)
        prices=-lp.ineqlin.marginals
        if lp.fun>1+1e-10:continue
        idx=np.flatnonzero(lp.x[:-1]>1e-9)
        prob=[Fraction(float(t)).limit_denominator(1000000) for t in lp.x[idx]]
        def valid():
            return sum(prob)==1 and min(prob)>0 and all(
                sum(int(z)*p for z,p in zip(row,prob))<=BOUND for row in A[:,idx])
        if not valid():
            import sympy as sp
            active=np.flatnonzero(abs(conc[:,idx]@lp.x[idx]-1)<1e-8)
            mat=sp.Matrix(np.vstack([np.ones(len(idx),dtype=np.int64),A[active][:,idx]]))
            inds=mat.T.rref()[1]
            if len(inds)==len(idx):
                rhs=sp.Matrix([1]+[BOUND]*len(active))
                prob=list(map(Fraction,mat[list(inds),:].inv()*rhs[list(inds),:]))
        if not valid():continue
        choices=list(columns.values());den=lcm(*(p.denominator for p in prob))
        packets=[[int(t*den),[pools[j][h].tolist() for j,h in enumerate(choices[k])]] for t,k in zip(prob,idx)]
        return {'policies':packets}
    _,edge=max((z,p) for z,p in zip(prices,PAIRS) if p[0]!=p[1])
    return {'edge':list(edge),'gap':float(lp.fun)-1}
def points_for(s):return [tuple(k*(SCALE//D) for k in V[i]) for i in CELLS[s]]
if __name__=='__main__':
    import sys,time
    for sid in map(int,sys.argv[1:]):
        t=time.perf_counter()
        r=mixture(points_for(sid),budget=70,seed=11+sid)
        print(sid,len(r.get('policies',[])),r.get('gap'),round(time.perf_counter()-t,2),flush=True)
