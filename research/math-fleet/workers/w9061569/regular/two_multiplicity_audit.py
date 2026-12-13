"""Exact controls for the two-multiplicity fixed-offset obstruction.
Actual small C4-free graphs, and separate synthetic arithmetic ledgers.
No large near-band graph or unrestricted Ramsey conclusion is claimed.
"""
from collections import defaultdict
from itertools import combinations
from math import gcd,isqrt
import json
import networkx as nx
import sympy as sp

X=sp.Symbol('x')
C=defaultdict(int)
records=[]

def ps(poly):
    """First four power sums of distinct roots of a monic squarefree polynomial."""
    a=[int(x) for x in poly.all_coeffs()]
    assert a[0]==1
    r=poly.degree(); P=[r]
    for k in range(1,5):
        P.append(-sum(a[i]*P[k-i] for i in range(1,min(k-1,r)+1))-(k*a[k] if k<=r else 0))
    return P

def ledger(H,d,p,q,m,k,t,v,u,w):
    assert m*p+k*q==H and m*t+k*v==-d
    assert m*u+k*w==(H+1)*d-d*d
    delta=q*t-p*v; gamma=q*u-p*w; Z=(d-1)*delta-gamma
    assert H*(delta*(q*d-w)+gamma*v)==q*d*Z
    modulus=H//gcd(H,q*d)
    assert Z%modulus==0
    if abs(Z)<modulus:
        assert Z==0
        assert u==p*d+(d-1)*t and w==q*d+(d-1)*v
    return Z,modulus

def controls():
    for i,G in enumerate(nx.graph_atlas_g()):
        if len(G)>1 and nx.is_connected(G): yield f'atlas-{i}',G
    for n in [8,9,10,11,12,13,14,15,16,17,18,19,20,24,30,40]: yield f'C{n}',nx.cycle_graph(n)
    for f in (nx.petersen_graph,nx.hoffman_singleton_graph,nx.heawood_graph,nx.desargues_graph,nx.dodecahedral_graph,nx.pappus_graph,nx.tutte_graph):
        yield f.__name__,f()
    G=nx.hoffman_singleton_graph()
    mark=next(nx.algorithms.isomorphism.GraphMatcher(G,nx.petersen_graph()).subgraph_isomorphisms_iter())
    yield 'Hoffman-Singleton minus Petersen',G.subgraph(set(G)-set(mark)).copy()
    for q in (2,3,5):
        pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
        G=nx.Graph();G.add_nodes_from(range(2*len(pts)))
        for i,u in enumerate(pts):
            for j,v in enumerate(pts):
                if sum(a*b for a,b in zip(u,v))%q==0:G.add_edge(i,len(pts)+j)
        yield f'PG({q}) incidence',G

for name,G in controls():
    ns=[set(G[v]) for v in G]
    if any(len(a&b)>1 for a,b in combinations(ns,2)):continue
    C['c4free_graphs']+=1
    n=len(G); d=min(dict(G.degree()).values()); H=n-1
    poly=sp.Poly(sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist()).charpoly(X).as_expr(),X)
    facs=sp.factor_list(poly)[1]
    if len(set(dict(G.degree()).values()))!=1:
        C['irregular_graphs']+=1
        # Exact rational root isolation to identify the principal factor.
        if sum(f.degree() for f,m in facs)<=6:
            top=[]
            for f,m in facs:
                iv=f.intervals(eps=sp.Rational(1,10**7))
                assert len(iv)==f.degree()
                top.append((iv[-1][0],f,m))
            top.sort(key=lambda x:x[0][0]); (lo,hi),fp,mp=top[-1]
            assert all(z[0][1]<lo for z in top[:-1])
            if fp.degree()==2:
                C['quadratic_principal_controls']+=1
                assert mp==1
                others=[(f,m) for f,m in facs if f!=fp]
                if len({m for f,m in others})==1 and others:
                    C['irregular_equal_other_multiplicity']+=1
                    M=others[0][1];T=ps(fp)[1];t=sum(ps(f)[1] for f,m in others)
                    assert T+M*t==0
                    assert not (0<T<M)
                    if len(others)==1 and others[0][0].degree()==4:
                        C['irregular_quadratic_plus_irreducible_quartic']+=1
                        records.append(dict(name=name,kind='irregular_quadratic_plus_quartic',n=n,d=d,principal_trace=T,other_trace=t,m=M,polynomial=str(poly.as_expr())))
        continue
    C['regular_graphs']+=1
    non=poly.exquo(sp.Poly(X-d,X))
    groups=defaultdict(lambda:sp.Poly(1,X))
    for f,m in sp.factor_list(non)[1]:groups[m]*=f
    P=[sum(m*ps(f)[i] for m,f in groups.items()) for i in range(5)]
    assert P[:3]==[H,-d,n*d-d*d]
    assert P[4]==n*(2*d*d-d)-d**4
    s=n-d*d
    assert P[4]-2*d*P[2]+H*d*d==d*(d-1)*(s+d)
    assert P[4]-H*d*d==d*(d-1)*(s-d)
    C['exact_regular_moment_ledgers']+=1
    if len(groups)==1:
        M=next(iter(groups));assert d%M==0
        C['one_multiplicity_controls']+=1
    if len(groups)!=2:continue
    (m,F),(k,Gp)=sorted(groups.items()); p,q=F.degree(),Gp.degree()
    _,t,u,_,_=ps(F);_,v,w,_,_=ps(Gp)
    Z,modulus=ledger(H,d,p,q,m,k,t,v,u,w)
    C['two_multiplicity_controls']+=1
    C['zero_defect_controls']+=int(Z==0)
    C['at_most_six_eigenvalue_controls']+=int(p+q<=5)
    if n in (d*d+d//2,d*d+d//2+1):
        C['nearest_band_two_multiplicity_controls']+=1
        records.append(dict(name=name,kind='nearest_band',n=n,d=d,p=p,q=q,m=m,k=k,Z=Z,modulus=modulus))
    elif Z==0:
        records.append(dict(name=name,kind='zero_defect',n=n,d=d,p=p,q=q,m=m,k=k,Z=Z,modulus=modulus))

# Positive arithmetic controls for the exact separated ledger, not realizations.
# Only profiles with integer positive multiplicities are used here.
for d in range(2,201):
    for p,q in [(2,1),(2,2),(2,3),(4,1)]:
        for a in range(1,q+1):
            if d%a:continue
            k=d//a
            for m in (k+1,d*d,d*d+1):
                H=m*p+k*q
                Z,modulus=ledger(H,d,p,q,m,k,0,-a,p*d,(q-a)*d+a)
                assert Z==0 and modulus>0
                C['synthetic_separated_ledgers']+=1

# Fixed-offset arithmetic, using doubled coordinates to avoid floating point.
for j in range(101):
    for parity in (0,1):
        for eta in (0,1):
            eps=(parity+j)%2;a0=4*j+1;b0=2*j*j+j-eps+2*eta
            if b0==2:
                C['exceptional_band_types']+=1
                continue
            assert a0%2 and a0*(a0*a0-2*a0-4*b0)!=0
            for shift in (0,2,20,200):
                d=10**10*(j+1)**6+parity+shift
                n=(d+j)**2+(d+j)//2+eta;H=n-1;s=n-d*d
                assert 2*s==a0*d+b0 and (b0-2)%gcd(H,d)==0
                D=2*d*d+(a0-2)*d+b0-2
                R=a0*(a0*a0-2*a0-4*b0)*d-(b0-2)*(2*b0+4-a0*a0)
                assert D==2*(H-d)
                assert 4*d*(d-1)*(a0*d+b0+2)==D*(2*a0*d+2*b0+4-a0*a0)+R
                assert 0<abs(R)<D
                C['fixed_offset_remainders']+=1
                for p,q in [(2,1),(2,2),(2,3),(4,1),(3,2)]:
                    B=isqrt(s+2*d-2)+1
                    bound=(d-1)*2*p*q*B+p*q*B*B
                    assert bound<H//gcd(H,q*d)
                    C['fixed_offset_modular_gaps']+=1

# Explicit finite threshold: exact integer overestimates of square roots.
for d in list(range(10**6,10**6+1000))+[10**8,10**8+1,10**12,10**12+1]:
    for eta in (0,1):
        if d%2==0 and eta==1:continue
        n=d*d+d//2+eta;H=n-1;s=n-d*d
        B=isqrt(4*d)+1
        assert gcd(H,d)<=3
        for p in range(1,5):
            for q in range(1,6-p):
                assert (d-1)*2*p*q*B+p*q*B*B < H//gcd(H,q*d)
                C['nearest_band_modular_gaps']+=1
        assert 100*d*(d-1)*(s+d)<=151*d**3
        for q in (2,3):
            for a in range(1,q+1):
                W2=(q-a)*d+a
                required=q*d*d+a*(d-1)*(s-d)
                # Upper bounds for the pair/triple identity with |W3|<=B*W2.
                if q==2:assert 2*required>W2*W2+2*a*a*W2-a**4
                else:assert 6*required>3*W2*W2+8*a*B*W2-6*a*a*W2+a**4
                C['nearest_band_fourth_moment_gaps']+=1
        C['nearest_band_orders']+=1

print(json.dumps(dict(counts=dict(C),controls=records,passed=True),sort_keys=True,indent=2))
