"""Canonical neutral Moran generator test for the half-transfer certificate."""
from rootconvex import *
from scipy.sparse.linalg import spsolve
import scipy.sparse as sp
def check(n):
 A=left_measure(n);B=right_measure(n);parts=[p for p in A if p[1]>0];ix={p:j for j,p in enumerate(parts)}
 rows=[];cols=[];ds=[]
 for j,p in enumerate(parts):
  for i in range(n):
   for k in range(i):
    if not p[i]:continue
    a=p[i]*p[k]
    for e in [-1,1]:
     v=list(p);v[i]+=e;v[k]-=e
     dest=tuple(sorted(v,reverse=True))
     if dest==p:continue
     rows.append(j);cols.append(j);ds.append(-a)
     if dest in ix:
      rows.append(ix[dest]);cols.append(j);ds.append(a)
 G=coo_matrix((ds,(rows,cols)),shape=(len(parts),len(parts))).tocsc()
 sol=spsolve(G,np.array([float(A[p]-B.get(p,0)) for p in parts]))
 i=np.argmin(sol)
 print(n,sol[i],parts[i],sum(sol < -1e-13),flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):check(n)
