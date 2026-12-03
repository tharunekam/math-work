"""Multi-distance integer certificates for h3 window coverage."""
import numpy as np
from height3_coarse import res,sep
from collections import Counter
from itertools import accumulate
from math import isqrt
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,kron,eye

def lag(s,W,d,shift=0):
    event=Counter()
    for e in res(s):event[shift-e]+=1;event[shift+W-e]-=1
    vals=sorted(event);n=0;group={}
    for x,y in zip(vals,vals[1:]):
        n+=event[x]
        if n:
            for z in range(x//d,(y-1)//d+1):group[z]=max(n,group.get(z,0))
    sc=Counter(group.values());u=np.array(sorted(sc));cts=np.array([sc[k] for k in u]);both={t for t in sep(s) if t<d};allow=[i for i in range(1,d) if i not in both]
    span=sorted(allow*2);lb=list(accumulate(span));maxk=1+sum(v<d for v in lb);ks=np.arange(maxk+1)
    mats=[];caps=[]
    # Any set of k sorted centers in a block of width d has, for every h≥1,
    # sum of its consecutive h-spaced differences at most h*(d-1).
    for R in sorted({i for b in range(6,d.bit_length()+1) for i in [1<<b,3*(1<<b)//2] if i<=d}):
        cap=2*sum(R-v for v in allow if v<R)
        vv=[sum(max(0,(k-h)*R-h*(d-1)) for h in range(1,k)) for k in ks]
        if max(vv)>0 and cap>0:mats.append(vv);caps.append(cap)
    mats.append([k*(k-1)//2 for k in ks]);caps.append(2*len(allow))
    MAT=np.array(mats,dtype=np.int64).T;caps=np.array(caps,dtype=np.int64);S=ks[:,None]*u[None,:];nc=len(ks);nb=len(u)
    lp=hstack([-csr_matrix(np.repeat(MAT,nb,axis=0)),-kron(np.ones((nc,1)),eye(nb))],format='csr');sol=linprog(np.r_[caps,cts],A_ub=lp,b_ub=-S.ravel(),bounds=(0,None),method='highs');best=None
    for den in [1024,65536,1048576]:
        p=np.maximum(0,np.rint(den*sol.x[:len(caps)]).astype(np.int64));numer=int(p@caps)+int(np.max(den*S-(MAT@p)[:,None],axis=0)@cts);bound=numer//den
        if best is None or bound<best[0]:best=(bound,p.tolist(),den,maxk)
    return best
if __name__=='__main__':
 import sys
 s,W=map(int,sys.argv[1:3]);print(s,W,min((lag(s,W,d,sh),d,sh) for d in [256,512,1024,2048,4096,8192,16384] for sh in [0,d//2]),flush=True)
