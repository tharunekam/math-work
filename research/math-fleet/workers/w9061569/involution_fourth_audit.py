import json
from fractions import Fraction as F
from itertools import product
import networkx as nx
import numpy as np

counts=dict(graphs=0,irregular=0,induced_fourth=0,centered_trace=0,
            hinge_points=0,quartic_profiles=0,strict_quartic_profiles=0,
            gain_profiles=0,scalar_profiles=0)
for g in nx.graph_atlas_g():
    n=len(g)
    if n<2 or not nx.is_connected(g): continue
    A=nx.to_numpy_array(g,dtype=np.int64);G=A@A
    if np.any(G-np.diag(np.diag(G))>1): continue
    counts['graphs']+=1;counts['irregular']+=int(len(set(A.sum(1)))>1)
    d=int(A.sum(1).min())
    for mask in range(1,1<<n):
        H=[i for i in range(n) if mask>>i&1];X=A[np.ix_(H,H)];r=X.sum(1);XX=X@X
        assert np.sum(XX*XX)==2*np.sum(r*r)-np.sum(r)
        counts['induced_fourth']+=1
        # Exact integer-scaled centered expansion; W = n X-d J.
        m=len(H);J=np.ones((m,m),dtype=np.int64);W=n*X-d*J;V=d*J
        W2=W@W;V2=V@V
        expansion=np.trace(W2@W2)+4*np.trace(W2@W@V)+4*np.trace(W2@V2)+2*np.trace(W@V@W@V)+4*np.trace(W@V2@V)+np.trace(V2@V2)
        assert expansion==n**4*np.trace(XX@XX)
        counts['centered_trace']+=1
for i in range(10001):
    s=F(i,10000)
    M=F(5,4)*s*s-F(125,512)*s**4
    assert M>=max(0,3*s/2-F(1,2))
    assert M-(3*s/2-F(1,2))==(5*s-4)**2*(16-8*s-5*s*s)/512
    counts['hinge_points']+=1
for i in range(1001):
    x=F(1,3)+F(i,6000);y=x-F(2,5)
    gap=F(1,2)-3*x/2+F(7,4)*x*x+F(125,512)*x**3*(2-x)-F(51,250)
    assert gap==-F(125,512)*y**4+F(25,256)*y**3+F(269,128)*y*y+F(23,320)*y+F(1,1000)
    assert gap>=2*y*y+F(23,320)*y+F(1,1000)>0
    counts['quartic_profiles']+=1;counts['strict_quartic_profiles']+=int(gap>0)
    for j in range(31):
        p=x+(1-x)*F(j,30)
        gain=lambda z:z*z*(F(125,512)*z*(2-z)-F(1,8))
        assert gain(p)>=gain(x)>=0
        counts['gain_profiles']+=1
for i in range(301):
    x=F(i,600);C=F(1,2)-2*x;a=F(1,2)+3*x;h=F(1,2)+x
    for j in range(101):
        p=x+(1-x)*F(j,100)
        e=max(C+h*p,C+a*p-F(9,8)*p*p,C+a*p-F(5,4)*p*p+F(125,512)*p**3*(2-p))
        assert e>=F(51,250)
        counts['scalar_profiles']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
