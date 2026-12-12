import json
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp

C=Counter(); x=sp.Symbol('x')

def tr(M): return int(np.trace(M))

def polarity(p):
    pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
    g=nx.Graph(); g.add_nodes_from(range(len(pts)))
    g.add_edges_from((i,j) for i,u in enumerate(pts) for j,v in enumerate(pts[:i]) if sum(a*b for a,b in zip(u,v))%p==0)
    return g

def support(B,d,s):
    poly=sp.Poly(sp.Matrix(B.tolist()).charpoly(x).as_expr(),x)
    fac=dict(sp.factor_list(poly)[1]); f=sp.Poly(x-2*d-s,x)
    assert fac[f]>0; fac[f]-=1
    return sum(f.degree()*max(0,m-fac.get(sp.Poly((-1)**f.degree()*f.as_expr().subs(x,-x),x),0)) for f,m in fac.items())

def audit(g):
    n=len(g)
    if not n: return
    A=nx.to_numpy_array(g,dtype=np.int64); A2=A@A
    G=A.sum(1); d=int(G.min()); D=int(G.max()); degsum=int(G.sum())
    if np.any(A2-np.diag(G)>1): return
    I=np.eye(n,dtype=np.int64); J=np.ones((n,n),dtype=np.int64)
    L=J-I-A2+np.diag(G); tau=tr(A2@A); H=tr(A@L@L); Z=tr(L@L@L)
    R=G-d-1; ell=int(L.sum())
    C['graphs']+=1; C['irregular']+=int(d!=D)
    for s in [-1,0,1,2,3]:
        Fm=s*A-L; V=Fm+np.diag(R); U=A2+s*A-d*I; B=2*A+s*I
        X=s*s*degsum+ell-2*s*(degsum-tau); Y=s**3*tau+3*s*H-Z
        assert tr(Fm@Fm)==X and tr(Fm@Fm@Fm)==Y
        assert tr(V@V)==X+int(R@R)
        assert tr(V@V@V)==Y+3*int(R@np.diag(Fm@Fm))+int(np.sum(R**3))
        assert np.array_equal(U,V+J)
        assert tr(B@U)==2*tau+3*s*degsum-s*d*n
        assert tr((B@U)@(B@U))==(4*d+s*s)*tr(U@U)+4*tr(U@U@U)
        C['shifted_graph_ledgers']+=1
        if d!=D or d==0: continue
        k=n-1-d*(d-1); a=s*d-k-1; p=d*d+(s-1)*d
        t=tr(B@U)-(2*d+s)*p; e=tr((B@U)@(B@U))-((2*d+s)*p)**2
        u2=tr(U@U)-p*p; u3=tr(U@U@U)-p**3
        assert u2==X+n-a*a and u3==Y-3*X-n-a**3
        assert e==(4*d+s*s)*u2+4*u3>=0
        assert t==2*tau+2*s*n*d-(2*d+s)*p
        C['regular_shifted_ledgers']+=1
        if n<=50:
            S=support(B,d,s); assert t*t<=S*e
            C['exact_shifted_support_checks']+=1
            C['nontrivial_pair_cancellation']+=int(S<n-1)

for g in nx.graph_atlas_g(): audit(g)
for g in [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(8),nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3))]: audit(g)
for p in [3,5,7,11,13]:
    g=polarity(p); audit(g); g.remove_edges_from(sorted(g.edges())[:p]); audit(g)
for d in range(10000,20001,100):
    n=d*d+d//2; k=3*d//2-1
    e=d*F(3*d,2)*(d*d-d)-3*n*k-n+F(3*d,2)**3
    cap=F(151,100)*n*d*d
    assert e<=cap
    for i in range(51):
        tau=F(i*n*d,100); T=tau-d**3+d*d
        assert -T>=F(99,200)*n*d and T*T>=F(4*n,25)*cap
        C['ordinary_finite_checks']+=1
for d in range(40000,80001,400):
    n=d*d+d//2; k=3*d//2-1; H=F(3*n*d,2)*(1+F(d,160)); assert F(d,160)**2>=k
    for i in range(101):
        tau=F(i*n*d,100); T=tau+d**3-d*d-d
        E=(d+1)*(F(3*n*d,2)+4*tau-F(d*d,4))+6*H-4*tau-3*n*k-n-F(d,2)**3
        cap=F(39,25)*n*d*d+4*d*tau
        assert T>=tau+F(999*n*d,1000) and E<=cap and T*T>=F(3*n,5)*cap
        C['one_finite_checks']+=1
for j in range(101):
    beta=2*j+F(3,2); lo=1-beta/4 if beta<=2 else 1/beta
    for i in range(101):
        rho=F(i,100)
        assert max((1-rho)**2/beta,rho*rho/(beta-1+2*rho))>=1/(4*beta)
        assert (1+rho)**2/(beta+4*rho)>=lo
        C['offset_ratio_checks']+=1
print(json.dumps({'counts':dict(sorted(C.items())),'passed':True},sort_keys=True,indent=2))
