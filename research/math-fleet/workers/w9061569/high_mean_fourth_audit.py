"""Exact finite checks of the new fourth-moment identity and scalar budgets.
Small graph tests do not verify an asymptotic theorem. No eigensolver used.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json
import networkx as nx
import numpy as np

counts=dict(graphs=0, irregular=0, binary_gram=0, fourth_moment=0,
            centered_expansion=0, capture_cauchy=0, scalar_budgets=0,
            square_distance=0)

def fro2(M): return sum(int(x)**2 for x in M.flat)
def check(G):
    n=len(G)
    if n<2: return
    A=nx.to_numpy_array(G,dtype=np.int64); deg=A.sum(1); d=int(deg.min())
    if d<1 or (A@A-np.diag(deg)).max()>1: return
    counts['graphs']+=1; counts['irregular']+=int(deg.max()!=d)
    marks=[deg>d,deg>=d+2,np.arange(n)%2==0,np.arange(n)%3==0]
    if n<=7: marks += [np.array(m,dtype=bool) for m in product([0,1],repeat=n)]
    for h in marks:
        X=A[np.ix_(~h,h)]; a,b=X.shape
        if a==0 or b==0: continue
        Gm=X.T@X; W=X@X.T; col=X.sum(0); row=X.sum(1)
        assert (Gm-np.diag(col)).max()<=1
        counts['binary_gram']+=1
        assert fro2(Gm)==fro2(W)==sum(int(t)**2 for t in col)+sum(int(t)*(int(t)-1) for t in row)
        counts['fourth_moment']+=1
        # Work at denominator n: nX=C0+M. Object integers prevent overflow.
        M=np.full(X.shape,d,dtype=object); C0=n*X.astype(object)-M
        parts=[U.T@V for U,V in product([C0,M],repeat=2)]
        total=sum(sum(int(x)*int(y) for x,y in zip(U.flat,V.flat)) for U,V in product(parts,repeat=2))
        assert total==n**4*fro2(Gm)
        assert fro2(M.T@M)==(d*d*a*b)**2
        counts['centered_expansion']+=1
        # Exact rational PSD contraction D: use gamma=1 and D=(I+ss^t/a)/2.
        # This tests the matrix capture step without pretending D is a spectral clip.
        s=np.array([(-1)**i for i in range(a)],dtype=object)
        D=a*np.eye(a,dtype=object)+np.outer(s,s); denom=2*a
        cap=sum(int(x)*int(y) for x,y in zip(D.flat,W.flat))
        assert cap**2<=fro2(D)*fro2(W)
        assert fro2(D)<=denom*sum(int(x) for x in np.diag(D))
        counts['capture_cauchy']+=1

for G in nx.graph_atlas_g(): check(G)
for G in [nx.cycle_graph(k) for k in range(5,21)]+[nx.star_graph(k) for k in (5,10,20,30)]+[nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph(),nx.dodecahedral_graph()]: check(G)
for den in range(1,501):
    for num in range((den+1)//2,den+1):
        p=F(num,den); q=p*(1-p)
        assert 1-p-q/(1-q)==(1-p)**3/(1-q)<=F(1,6)
        assert F(1,2)-F(1,6)==F(1,3)
        counts['scalar_budgets']+=1
for h in range(1,501):
    for d in (h*h+h,h*h+h//2,h*h+3*h//2):
        m=isqrt(d); assert min(d-m*m,(m+1)**2-d)==min(abs(d-k*k) for k in range(max(0,m-2),m+4))
        counts['square_distance']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
