"""Exact integer/rational checks for the clipped spectral energy proof.
Synthetic spectral matrices are not graph realizations. Small graphs check finite identities,
not the asymptotic theorem. No numerical eigensolver is used.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import json
import networkx as nx
import numpy as np

counts = dict(graphs=0, irregular=0, nearest_band=0, fixed_band=0,
              row_diagonals=0, centered_degree_checks=0, graph_cross_checks=0,
              regular_centering_checks=0, synthetic_spectra=0,
              exact_graph_spectra=0, clip_commutation=0, clip_distance=0,
              leakage=0, complement_capacity=0, clip_perturbation=0,
              threshold_profiles=0, cross_gap_profiles=0, negative_x_profiles=0,
              scalar_equalities=0, strict_threshold_profiles=0)

def tr(A): return int(np.trace(A))
def fro2(A): return int(np.sum(A*A))
def check_graph(G):
    n=len(G)
    if n<2: return
    A=nx.to_numpy_array(G,dtype=np.int64); deg=A.sum(1); d=int(deg.min()); A2=A@A
    if d<1 or (A2-np.diag(deg)).max()>1: return
    I=np.eye(n,dtype=np.int64); J=np.ones_like(A); u=deg-d; S=n+d-d*d
    Q=J+d*I-A2; Q2=Q@Q
    assert np.array_equal(np.diag(Q2),S-(d+1)*u+u*u-A@u)
    assert tr(Q2)==n*S-(2*d+1)*int(u.sum())
    counts['graphs']+=1; counts['irregular']+=int(deg.max()!=d); counts['row_diagonals']+=n
    for j in range(4):
        if n in ((d+j)**2+(d+j)//2,(d+j)**2+(d+j)//2+1):
            counts['fixed_band']+=1; counts['nearest_band']+=int(j==0)
    z=n*u-int(u.sum()); az=A@z
    if d>=2:
        assert int(az@az)<=(d+S)*int(z@z)
        counts['centered_degree_checks']+=1
    marks=[u>0,u>=2,np.arange(n)%2==0,np.arange(n)%3==0]
    if n<=7: marks += [np.array([(mask>>i)&1 for i in range(n)],dtype=bool) for mask in range(1<<n)]
    for h in marks:
        P=np.diag((~h).astype(np.int64)); C=P@A@(I-P)
        assert fro2(A@P-P@A)==2*fro2(C)
        assert fro2(C)==int(A[np.ix_(~h,h)].sum())
        counts['graph_cross_checks']+=1
    if int(deg.max())==d:
        # M=dI-A²+(d²-d)J/n. Compare exact rank-one centering and squared trace.
        M=n*(d*I-A2)+(d*d-d)*J
        assert np.array_equal(n*Q-M,(n+d-d*d)*J)
        assert np.array_equal(M@J,np.zeros_like(M))
        assert n*n*tr(Q2)-tr(M@M)==n*n*S*S
        counts['regular_centering_checks']+=1

def check_clip(A, aden, B, bden, T, tden, gamma, d, marks):
    n=A.shape[0]; I=np.eye(n,dtype=np.int64)
    assert np.array_equal(B@T,T@B)
    assert int(gamma*tden)==gamma*tden
    D=int(gamma*tden)*I-T
    counts['clip_commutation']+=1
    for h in marks:
        H=np.diag(h.astype(np.int64)); L=I-H
        C=L@B@H
        high=F(tr(H@T),tden)
        R=T-int(gamma*tden)*L
        assert F(fro2(R),tden*tden)<=gamma*(gamma*int((~h).sum())-F(tr(T),tden)+2*high)
        counts['clip_distance']+=1
        assert fro2(B@L-L@B)==2*fro2(C)
        W=C@C.T
        tc=F(tr(T@W),tden*bden*bden)
        assert 0<=tc<=4*d*high
        counts['leakage']+=1
        dc=F(tr(D@W),tden*bden*bden)
        assert dc==gamma*F(fro2(C),bden*bden)-tc
        assert 0<=dc<=d*F(tr(L@D),tden)
        counts['complement_capacity']+=1

def had(n):
    H=np.ones((1,1),dtype=np.int64)
    while len(H)<n: H=np.block([[H,H],[H,-H]])
    return H

for G in nx.graph_atlas_g(): check_graph(G)
for G in [nx.from_graph6_bytes(b'Iu?gqWcCg'),nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph(),nx.hoffman_singleton_graph()]+[nx.cycle_graph(k) for k in range(5,26)]+[nx.star_graph(k*k) for k in range(2,11)]: check_graph(G)

for n in [4,16]:
    H=had(n); assert np.array_equal(H.T@H,n*np.eye(n,dtype=np.int64))
    for s in [2,3,4]:
        d=s*s
        for seed in range(7):
            mu=np.array([d]+[((i*7+seed*3)%(4*s+1))-2*s for i in range(1,n)],dtype=np.int64)
            beta=np.clip(mu,-s,s); beta[0]=0
            fs=[F(0)]+[F((d-int(x)**2)**2,d) for x in mu[1:]]
            A=(H*mu)@H.T; B=(H*beta)@H.T
            assert F(fro2(A-B),n*n)<=d*d+sum(fs)
            counts['clip_perturbation']+=1; counts['synthetic_spectra']+=1
            marks=[np.arange(n)%2==0,np.arange(n)%3==0,np.arange(n)<n//2,np.arange(n)==seed%n]
            for gamma in [F(1),F(5,4),F(3,2),F(2)]:
                ts=[min(f,gamma) for f in fs]; den=lcm(*[t.denominator for t in ts],gamma.denominator)
                T=(H*np.array([int(t*den) for t in ts],dtype=np.int64))@H.T
                check_clip(A,n,B,n,T,n*den,gamma,d,marks)

# Genuine degree-four C4-free incidence graph of PG(2,3).  It is not in the
# nearest Ramsey band.  Its exact eigenvalues are ±4 and ±sqrt(3); squared
# spectral data and both clipped matrices are rational.
points=[]
for z in product(range(3),repeat=3):
    if any(z) and next(v for v in z if v)!=2: points.append(z)
n0=len(points); assert n0==13
G=nx.Graph(); G.add_nodes_from(range(2*n0))
for i,p in enumerate(points):
    for j,q in enumerate(points):
        if sum(x*y for x,y in zip(p,q))%3==0: G.add_edge(i,n0+j)
check_graph(G)
n=2*n0; d=4; A=nx.to_numpy_array(G,dtype=np.int64); J=np.ones_like(A); I=np.eye(n,dtype=np.int64)
sign=np.array([1]*n0+[-1]*n0,dtype=np.int64); Jm=np.outer(sign,sign)
assert np.array_equal(A@J,d*J) and np.array_equal(A@Jm,-d*Jm)
assert np.array_equal(n*(A@A),3*n*I+13*(J+Jm))
B=n*A-4*J+2*Jm  # principal zero, -4 clipped to -2
assert F(fro2(n*A-B),n*n)==20
counts['clip_perturbation']+=1; counts['exact_graph_spectra']+=1
for gamma in [F(1),F(5,4),F(3,2),F(2)]:
    T=n*I-J-Jm+int(4*gamma)*Jm # denominator 4*n; other modes 1/4
    marks=[np.arange(n)%2==0,np.arange(n)%3==0,np.arange(n)<n0,np.arange(n)==0]
    check_clip(A,1,B,n,T,4*n,gamma,d,marks)

# Exact rational minimization and split at x=2/5.
def bound(g): return (12-8*g-g*g)/(8*(4-g))
def f1(p,x,g): return F(3,2)-2*x-g*(1-p)-2*p*(F(1,2)-x)+g*p*(1-p)/2
def f2(p,x,g): return F(3,2)-2*x-g*(1-p)+g*p*(1-p)-5*p*(F(1,2)-x)
for gi in range(100,201):
    g=F(gi,100)
    for xi in range(51):
        x=F(xi,100)
        for pi in range(xi,101):
            p=F(pi,100)
            v=f1(p,x,g); assert v>=bound(g)
            assert v-f1(x,x,g)==(p-x)*(g-1+2*x+g*(1-p-x)/2)
            assert 8*(4-g)*f1(x,x,g)-(12-8*g-g*g)==(2*(4-g)*x+3*(g-2))**2
            counts['threshold_profiles']+=1; counts['strict_threshold_profiles']+=int(v>bound(g))
            if g==1:
                assert max(v,f2(p,x,g))>=F(7,50)
                counts['cross_gap_profiles']+=1
                if max(v,f2(p,x,g))==F(7,50):
                    assert p==x==F(2,5)
                    counts['scalar_equalities']+=1
    for xi in range(-100,1):
        x=F(xi,100); assert F(3,2)-2*x-g>=bound(g)
        counts['negative_x_profiles']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
