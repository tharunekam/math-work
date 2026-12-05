"""The 14-edge nine-vertex graph dominating all residual nine-vertex supports."""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection

N=9
EDGES=((0,6),(0,7),(0,8),(1,5),(1,7),(1,8),(2,4),(2,6),(2,8),
      (3,4),(3,5),(3,8),(4,7),(5,6))
NE=[sum(1<<(b if a==i else a) for a,b in EDGES if i in (a,b)) for i in range(N)]
MASK=(1<<N)-1
def vs(m):return [i for i in range(N) if m>>i&1]
def independent(m):return all(not (NE[i]&m) for i in vs(m))
INDS=[m for m in range(512) if independent(m)]
MAX=[m for m in INDS if all(NE[i]&m for i in vs(MASK^m))]
def row(m):return np.array([int(m>>i&1) for i in range(N)])
T=np.ones(N,dtype=int)
C=np.array([row(1<<i) for i in range(N)]+[2*T-5*row(m) for m in MAX])

def vertices():
    A=C[:,:-1]-C[:,-1,None];b=C[:,-1]
    r=linprog(np.r_[np.zeros(N-1),-1.],A_ub=np.c_[-A,np.linalg.norm(A,axis=1)],b_ub=b,bounds=[(None,None)]*(N-1)+[(0,None)])
    h=HalfspaceIntersection(np.c_[-A,-b],r.x[:-1])
    out=[]
    for p in h.intersections:
        x=[F(float(z)).limit_denominator(10**5) for z in p];x.append(1-sum(x))
        assert all(sum(a*b for a,b in zip(x,g))>=0 for g in C)
        out.append(tuple(x))
    return sorted(set(out))

if __name__=='__main__':
    vv=vertices();print(len(vv))
    from collections import Counter
    print(Counter(sum(a>0 for a in v) for v in vv));print(Counter(max(a.denominator for a in v) for v in vv))
