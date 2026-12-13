import json
from fractions import Fraction as F
from itertools import combinations
import networkx as nx
import numpy as np

counts = dict(graphs=0, irregular=0, nearest_band=0, fourth_identity=0,
              ordered_edge_checks=0, rational_involution_checks=0,
              covariance_checks=0, strict_covariance=0, scalar_barriers=0,
              scalar_high=0, fourth_improvement=0)
for g in nx.graph_atlas_g():
    n=len(g)
    if n<2 or not nx.is_connected(g): continue
    A=nx.to_numpy_array(g,dtype=np.int64)
    gram=A@A
    if np.any((gram-np.diag(np.diag(gram)))>1): continue
    d=int(A.sum(1).min())
    counts['graphs']+=1
    counts['irregular']+=int(len(set(A.sum(1)))>1)
    counts['nearest_band']+=int(n in [d*d+d//2,d*d+d//2+1])
    for mask in range(1,1<<(n-1)):
        H=[i for i in range(n) if mask>>i&1]; L=[i for i in range(n) if i not in H]
        X=A[np.ix_(L,H)]; B=X.T@X
        degL=X.sum(0);degH=X.sum(1)
        assert int(np.sum(B*B))==int(np.sum(degL**2)+np.sum(degH*(degH-1)))
        counts['fourth_identity']+=1
        Z=A[np.ix_(H,H)]
        assert int(np.sum(Z*Z))==2*g.subgraph(H).number_of_edges()
        counts['ordered_edge_checks']+=1

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def add(A,B):return [[a+b for a,b in zip(row,col)] for row,col in zip(A,B)]
def scale(c,A):return [[c*a for a in row] for row in A]
for n in range(2,7):
    I=[[F(i==j) for j in range(n)] for i in range(n)]
    for k in range(1,5):
        v=[F((i+1)*(-1 if (i+k)%3==0 else 1)+k) for i in range(n)]
        U=add(I,[[ -2*a*b/sum(c*c for c in v) for b in v] for a in v])
        assert mul(U,U)==I
        D=[[F((i*k+1)%7,7) if i==j else F(0) for j in range(n)] for i in range(n)]
        T=scale(F(1,2),add(D,mul(mul(U,D),U)))
        assert mul(U,T)==mul(T,U)
        t=tr(T)/n; W=add(T,scale(-t,I))
        assert tr(mul(W,W))/n<=t*(1-t)
        for mask in range(1,(1<<n)-1):
            P=[[F(i==j and bool(mask>>i&1)) for j in range(n)] for i in range(n)]
            p=tr(P)/n;b=tr(mul(P,T))/n;R=mul(mul(U,P),U)
            Z=add(add(P,R),scale(-2*p,I))
            overlap=tr(mul(P,R))/n
            assert tr(mul(Z,Z))/n==2*p+2*overlap-4*p*p
            assert tr(mul(W,Z))/n==2*(b-p*t)
            lhs=(2*(b-p*t))**2;rhs=(2*p+2*overlap-4*p*p)*t*(1-t)
            assert lhs<=rhs
            counts['rational_involution_checks']+=1;counts['covariance_checks']+=1;counts['strict_covariance']+=int(lhs<rhs)
for i in range(301):
    x=F(i,700)
    for k in range(51):
        y=F(3,7)-x;z=F(k,50);t=F(107,80)-2*x+z
        lhs=2*x*(t-F(1,2)+x)**2-(1-x)*t*(1-t)
        rhs=2*y**3+F(10,7)*y*y+F(22599,313600)*y+F(153,219520)+z*(F(67,40)-F(93,40)*x)+(1+x)*z*z
        assert lhs==rhs and rhs>0
        counts['scalar_barriers']+=1
for i in range(300,351):
    x=F(i,700)
    for k in range(51):
        p=x+(1-x)*F(k,50);y=x-F(3,7)
        lhs=F(1,2)-2*x+p*(5*x-F(1,2))-p*p-F(13,80)
        rhs=(p-x)*(4*x-F(1,2)-p)+4*y*y+F(13,14)*y+F(3,3920)
        assert lhs==rhs and rhs>0
        counts['scalar_high']+=1
for i in range(1,100):
    p=F(i,100);q=p*(1-p)
    for k in range(21):
        b=F(k,1000);c=max(F(0),q-4*b)
        assert (c*c/(q*(1-q))>c)==(4*b<q*q)
        counts['fourth_improvement']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
