from fractions import Fraction
from functools import reduce
from math import gcd,lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack, hstack

def certificate(A,y,normalizers=()):
 A=A.tocsc(); y=np.asarray(y,dtype=np.int64)
 rows=A.shape[0]
 cons=vstack([-A.T,csc_matrix(y.reshape(1,-1))],format='csc')
 L=hstack([cons,-cons],format='csc')
 rhs=np.zeros(L.shape[0]);rhs[-1]=-1
 res=linprog(np.ones(2*rows),A_ub=L,b_ub=rhs,bounds=(0,None),method='highs')
 if not res.success:raise ValueError(res.message)
 raw=res.x[:rows]-res.x[rows:]
 if normalizers:
  bycol=A[np.asarray(normalizers)].tocsc()
  assert np.all(bycol.data==1) and np.all(np.diff(bycol.indptr)==1)
  for scale in [100000,10000000,1000000000]:
   approx=np.rint(raw*scale).astype(np.int64)
   assert max(abs(approx))<2**45
   violations=-np.asarray(A.T @ approx,dtype=np.int64)
   corrections=np.zeros(len(normalizers),dtype=np.int64)
   np.maximum.at(corrections,bycol.indices,violations)
   approx[normalizers]+=corrections
   v=[int(q) for q in approx]
   d=reduce(gcd,v);v=[w//d for w in v]
   if check(A,y,v):return [[i,z] for i,z in enumerate(v) if z]
 for maxden in [10000,1000000,10000000000]:
  v=[Fraction(float(w)).limit_denominator(maxden) if abs(w)>1e-8 else Fraction(0) for w in raw]
  scale=lcm(*(q.denominator for q in v));v=[int(q*scale) for q in v]
  d=reduce(gcd,v);v=[w//d for w in v]
  if check(A,y,v):return [[i,z] for i,z in enumerate(v) if z]
 raise ValueError(('no exact separator',A.shape))

def check(A,y,v):
 A=A.tocsc()
 if sum(x*int(yy) for x,yy in zip(v,y))>=0:return False
 for j in range(A.shape[1]):
  if sum(v[int(A.indices[k])]*int(A.data[k]) for k in range(A.indptr[j],A.indptr[j+1]))<0:return False
 return True
