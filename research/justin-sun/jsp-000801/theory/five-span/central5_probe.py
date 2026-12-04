from itertools import combinations,product,permutations
from math import gcd
import numpy as np
import random
from pathlib import Path
def norm(v):
 v=tuple(map(int,v));q=next((x for x in v if x),0)
 return tuple(t//(gcd(*v)*(1 if q>0 else -1)) for t in v) if q else v
D=5
E=np.eye(5,dtype=np.int64);T=np.array([E[i]+E[j]-E[k] for i,j,k in combinations(range(5),3)])
arms=[(i,4) for i in range(4)]+[(2,3)]
F=np.array([2*(E[i]+E[j])-np.ones(5,dtype=np.int64) for i,j in arms])
sig=np.array([v for v in product((-1,0,1),repeat=6) if next((a for a in v if a),0)==1 and sum(c!=0 for c in v)%2==0],dtype=np.int64)
gens=[(tuple(i for i in range(10) if i!=j),(0,1,2,3)) for j in range(10)]+[(tuple(range(10)),a) for a in list(combinations(range(4),3))+[(2,3,4)]]
def signed_perms(n):
 return [(p,(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])) for p in permutations(range(n))]
def rays(ineq):
    matrices=ineq[list(combinations(range(len(ineq)),4)),:]
    cof=np.zeros((len(matrices),5),dtype=np.int64)
    for i in range(5):
      sub=matrices[:,:,[j for j in range(5) if j!=i]]
      for p,sgn in signed_perms(4):
       cof[:,i]+= ((-1)**i)*sgn*np.prod(sub[:,range(4),p],axis=1)
    dots=cof@ineq.T
    pos=cof[np.logical_and(np.all(dots>=0,axis=1),np.any(dots>0,axis=1))]
    neg=-cof[np.logical_and(np.all(dots<=0,axis=1),np.any(dots<0,axis=1))]
    vv=np.concatenate([pos,neg])
    vv=vv//np.gcd.reduce(np.abs(vv),axis=1)[:,None]
    return np.unique(vv,axis=0)
def setup(which):
    ts,fs=gens[which];vs=np.concatenate([E,T[list(ts)],F[list(fs)]])
    constraints=[E[0]]+[E[k]-E[k-1] for k in range(1,5)]
    for t in ts:
      v=T[t];i=next(i for i in range(5) if v[i]);constraints.extend([E[i]+v,E[i]-v])
    for f in fs:
      constraints.extend([E[0]+F[f],E[0]-F[f]])
    A=np.array(sorted(set(tuple(v) for v in constraints)))
    gg={norm(v) for v in product((-1,0,1),repeat=5) if any(v)}
    for a,b in combinations(vs,2):
      gg.update([norm(a+b),norm(a-b)])
    return vs,A,gg
def main(which):
 vs,A,gg=setup(which); rs=rays(A)
 assert len(rs) and np.all(np.sum(rs,axis=0)@A.T>0)
 cc=list(combinations(range(18),6));random.Random(223).shuffle(cc)
 print(which,'rays',len(rs),flush=True);small=999
 for c in cc:
  m=sig@vs[list(c)]; zz=m@rs.T
  if np.any(np.all(zz==0,axis=1)):continue
  m=m[(zz.min(axis=1)<0)&(zz.max(axis=1)>0)]
  rows={w for v in m if (w:=norm(v)) not in gg and sum(w)%2==0}
  if len(rows)<small:
   small=len(rows);best=c
  if small==0:break
 print(which,'best',small,best,flush=True)
 return which,small,best
if __name__=='__main__':
 import sys
 for i in ([int(sys.argv[1])] if len(sys.argv)>1 else range(15)):main(i)
