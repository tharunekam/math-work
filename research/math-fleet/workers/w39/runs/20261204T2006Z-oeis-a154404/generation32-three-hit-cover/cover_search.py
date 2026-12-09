"""Finite covering search only: no assertion about unrestricted Fibonacci indices."""
import sympy as sp, numpy as np
from math import gcd
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix
import json,sys
T=int(sys.argv[1]);m0=int(sys.argv[2]);lim=int(sys.argv[3]) if len(sys.argv)>3 else 200000
G=gcd(int(sp.fibonacci(T)),int(sp.fibonacci(T+1))-1)
P=[p for p in sp.primerange(3,lim) if G%p==0]
U=[u for u in range(T) if gcd(u,T)==1]
I=sorted(set(m*u%T for m in (m0,2*m0) for u in U))
rows=[];cols=[];variables=[]
for j,p in enumerate(P):
 a,b=0,1;v=[]
 for _ in range(T):v.append(a);a,b=b,(a+b)%p
 assert (a,b)==(0,1)
 d={}
 for i,t in enumerate(I):
  if v[t]:d.setdefault(v[t],[]).append(i)
 for r,indices in d.items():
  k=len(variables);variables.append((p,r));rows.extend(indices+[len(I)+j]);cols.extend([k]*(len(indices)+1))
A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(I)+len(P),len(variables))).tocsc()
lower=np.r_[np.full(len(I),3),np.zeros(len(P))];upper=np.r_[np.full(len(I),np.inf),np.ones(len(P))]
res=milp(np.ones(len(variables)),integrality=np.ones(len(variables)),bounds=Bounds(0,1),constraints=LinearConstraint(A,lower,upper),options={'time_limit':8.0})
print('T,m0,P,I,status',T,m0,len(P),len(I),res.message,flush=True)
if res.x is not None:
 solution=[variables[i] for i,x in enumerate(res.x) if x>.5]
 def f(t,p):
  a,b=0,1
  for _ in range(t):a,b=b,(a+b)%p
  return a
 hits=[sum(f(t,p)==r for p,r in solution) for t in I]
 if min(hits)>=3:
  print(json.dumps(dict(T=T,m0=m0,residues=solution,min_hits=min(hits),index_count=len(I),hit_hist={h:hits.count(h) for h in set(hits)})),flush=True)
