"""Test the canonical squared-gap coefficients obtained by linear contraction to the mean."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import right_measure,partitions
from math import factorial,prod
from collections import Counter
from fractions import Fraction as F
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
import numpy as np

def model(n,distribution=None):
 r=2*n-2;N=r-2
 states=[]
 for x in range(N+1):
  for y in range(x+1):
   if x+y>N:continue
   for q in partitions(N-x-y,length=n-2):
    states.append((x,y)+q+(0,)*(n-2-len(q)))
 ids={p:i for i,p in enumerate(states)}
 B=right_measure(n) if distribution is None else distribution
 coeff={p:v*prod(factorial(k) for k in Counter(p).values())/factorial(n) for p,v in B.items()}
 g=[];rows=[];cols=[];vals=[]
 for row,p in enumerate(states):
  x,y,*q=p;l=x+y+2
  h=[coeff.get(tuple(sorted((j,l-j,*q),reverse=True)),F()) for j in range(x+2)]
  S=sum((j+1)*h[j+1]-(l-j)*h[j] for j in range(x+1))
  g.append(S*prod(map(factorial,p))/factorial(N))
  off=Counter()
  for i,c in enumerate(p):
   if not c:continue
   for j in range(n):
    if i==j:continue
    w=list(p);w[i]-=1;w[j]+=1
    key=tuple(sorted(w[:2],reverse=True)+sorted(w[2:],reverse=True))
    if key!=p:off[ids[key]]+=c
  rows.append(row);cols.append(row);vals.append(2*n+sum(off.values()))
  for col,val in off.items():rows.append(row);cols.append(col);vals.append(-val)
 return states,coo_matrix((vals,(rows,cols)),shape=(len(g),len(g))).tocsc(),g

if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  p,M,g=model(n)
  q=spsolve(M,np.array([float(v*n**(2*n-2)) for v in g]))
  ids=[i for i,v in enumerate(q) if v<0]
  i=int(np.argmin(q))
  print(n,len(p),len(ids),q[i],p[i],flush=True)
