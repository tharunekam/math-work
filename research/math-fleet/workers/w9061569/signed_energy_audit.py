import json, math
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp

counts = Counter()
examples = []
x = sp.Symbol('x')

def tr(M):
    return int(np.trace(M))

def polarity(p):
    pts = [(1,a,b) for a in range(p) for b in range(p)] + [(0,1,a) for a in range(p)] + [(0,0,1)]
    g = nx.Graph(); g.add_nodes_from(range(len(pts)))
    g.add_edges_from((i,j) for i,u in enumerate(pts) for j,v in enumerate(pts[:i]) if sum(a*b for a,b in zip(u,v))%p==0)
    return g

def unmatched(B,d):
    poly = sp.Poly(sp.Matrix(B.tolist()).charpoly(x).as_expr(),x)
    fac = {f: m for f,m in sp.factor_list(poly)[1]}
    principal = sp.Poly(x-(2*d+1),x)
    assert fac.get(principal,0)>0
    fac[principal] -= 1
    ans = 0
    for f,m in fac.items():
        opposite = sp.Poly((-1)**f.degree()*f.as_expr().subs(x,-x),x)
        ans += f.degree()*max(0,m-fac.get(opposite,0))
    return ans

def audit(g):
    n = len(g)
    if n==0: return
    A = nx.to_numpy_array(g,dtype=np.int64); A2=A@A
    I=np.eye(n,dtype=np.int64); J=np.ones((n,n),dtype=np.int64)
    deg=A.sum(1); d=int(deg.min()); D=int(deg.max())
    if np.any(A2-np.diag(deg)>1): return
    L=J-I-A2+np.diag(deg)
    assert np.all((L==0)|(L==1))
    assert tr(A2@L)==0
    tau=tr(A2@A); H=tr(A@L@L); Z=tr(L@L@L)
    ell=L.sum(1); K=int(ell.max()); b=tr(A@L)
    assert tau+b==int(deg.sum())
    Fm=A-L; r=deg-d-1; V=Fm+np.diag(r)
    assert tr(Fm@Fm)==int(ell.sum()-deg.sum())+2*tau
    assert tr(Fm@Fm@Fm)==tau+3*H-Z
    assert tr(V@V)==tr(Fm@Fm)+int(r@r)
    assert tr(V@V@V)==tr(Fm@Fm@Fm)+3*int(r@np.diag(Fm@Fm))+int(np.sum(r**3))
    U=A2+A-d*I; B=2*A+I
    assert np.array_equal(U,V+J)
    assert tr(B@U)==2*tau+3*int(deg.sum())-d*n
    assert tr((B@U)@(B@U))==(4*d+1)*tr(U@U)+4*tr(U@U@U)
    counts['graphs']+=1; counts['irregular']+=int(d!=D)
    for i in range(n):
        m=int(L[i]@A@L[i]); k=int(ell[i]); assert max(0,m-k)**2<=k**3
        counts['leave_neighborhood_bounds']+=1
    assert H==sum(int(L[i]@A@L[i]) for i in range(n))
    if d!=D or d==0: return
    h=n-d*d; k=n-1-d*(d-1)
    t=tr(B@U)-(2*d+1)*d*d
    e=tr((B@U)@(B@U))-((2*d+1)*d*d)**2
    u2=tr(U@U)-d**4; u3=tr(U@U@U)-d**6
    assert t==2*tau+d*(2*h-d)
    assert u2==h*d*d+2*tau
    assert u3==3*H-Z-5*tau-3*n*h+2*n+h**3
    assert e==(4*d+1)*u2+4*u3>=0
    counts['regular_ledgers']+=1
    if n<=50:
        s=unmatched(B,d); assert t*t<=s*e
        counts['exact_support_checks']+=1
        counts['nontrivial_pair_cancellation']+=int(s<n-1)
        counts['nonzero_centered_trace']+=int(t!=0)
        if n in (d*d+d//2,d*d+d//2+1):
            counts['actual_band_controls']+=1
            examples.append(dict(n=n,d=d,tau=tau,S=s,T=t,E=e))

for g in nx.graph_atlas_g(): audit(g)
for g in [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(8),nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3))]: audit(g)
for p in [3,5,7,11,13]:
    g=polarity(p); audit(g)
    g.remove_edges_from(sorted(g.edges())[:p]); audit(g)
for d in range(10000,20001,100):
    n=d*d+d//2; k=3*d//2-1
    H=F(n*3*d,2)*(1+F(d,80))
    assert F(d,80)**2>=k
    for i in range(50,101):
        tau=F(i*n*d,100)
        E=(4*d+1)*(F(d**3,2)+2*tau)+4*(3*H-5*tau-3*n*F(d,2)+2*n+F(d,2)**3)
        cap=F(56,25)*n*d*d+8*d*tau
        assert E<=cap and F(4*n,25)*cap<=(2*tau)**2
        counts['finite_threshold_checks']+=1
print(json.dumps({'counts':dict(sorted(counts.items())),'band_examples':examples,'passed':True},sort_keys=True,indent=2))
