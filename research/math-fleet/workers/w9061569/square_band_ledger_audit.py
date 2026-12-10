#!/usr/bin/env python3
"""Exact rational audit of the two-degree square-band leave ledger."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
import networkx as nx


def is_c4_free(G):
    return all(len(set(G[i]) & set(G[j])) <= 1 for i,j in combinations(G,2))


def equality_control():
    # D=3, N=10. Identify both five-vertex classes with Z/5Z.
    G=nx.Graph(); G.add_nodes_from(range(10))
    for i in range(5):
        G.add_edge(i,(i+1)%5)
        for j in ((i+2)%5,(i-2)%5):
            G.add_edge(i,5+j)
    return G


def subdivide(G):
    H=nx.Graph(); H.add_nodes_from(G)
    for i,(v,w) in enumerate(G.edges(),start=len(G)):
        H.add_edges_from(((v,i),(w,i)))
    return H


def polarity(p):
    pts=[(1,i,j) for i in range(p) for j in range(p)]+[(0,1,i) for i in range(p)]+[(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,j in combinations(G,2):
        if sum(a*b for a,b in zip(pts[i],pts[j]))%p==0: G.add_edge(i,j)
    return G


def affine_incidence(p):
    G=nx.Graph(); G.add_nodes_from(range(2*p*p))
    for x in range(p):
        for y in range(p):
            for m in range(p):
                z=(y-m*x)%p
                G.add_edge(x*p+y,p*p+m*p+z)
    return G


def audit():
    C=Counter()
    graphs=[G for G in nx.graph_atlas_g() if len(G)>0 and is_c4_free(G)]
    graphs += [equality_control()]
    for q in (3,5,6,7,8,9,10,11,12):
        G=nx.cycle_graph(q); G.add_edges_from((i,q+i) for i in range(q)); graphs.append(G)
    graphs += [nx.disjoint_union(affine_incidence(p),affine_incidence(q)) for p,q in ((3,5),(5,7))]
    graphs += [subdivide(nx.complete_graph(q)) for q in range(5,15)]
    graphs += [subdivide(nx.complete_bipartite_graph(q,q)) for q in range(4,10)]
    for p in (3,5,7,11):
        G=polarity(p); graphs.append(G)
        # Disjoint unions supply additional irregular controls without adding codegrees.
        graphs.append(nx.disjoint_union(G,nx.empty_graph(1)))
        graphs.append(nx.disjoint_union(G,nx.cycle_graph(5)))
    for G in graphs:
        assert is_c4_free(G)
        C['graphs']+=1
        N=len(G); g=dict(G.degree()); vals=sorted(set(g.values()))
        if len(vals)!=2: continue
        C['two_degree_graphs']+=1
        lo,hi=vals
        if hi-lo<2: continue
        H=[i for i in G if g[i]==hi]; T=[i for i in G if g[i]==lo]; h=len(H); l=len(T)
        L={i:{j for j in G if i!=j and not (set(G[i]) & set(G[j]))} for i in G}
        ell={i:len(L[i]) for i in G}
        assert all(ell[i]==N-1-sum(g[j]-1 for j in G[i]) for i in G)
        E=sum(len(L[i]&set(H)) for i in H)//2
        assert 2*E==sum(len(L[i]&set(H)) for i in H)
        if E: C['positive_high_internal_leave_graphs']+=1
        for D in range(lo+1,hi):
            a=D-lo; b=hi-D; m=a+b; r=N-D*D
            u=F(sum(g.values()),N)-D
            e=F(sum(ell[i] for i in H),h)
            x={i:g[i]-D for i in G}
            ax={i:sum(x[j] for j in G[i]) for i in G}
            w={i:x[i]-u for i in G}
            aw={i:sum(w[j] for j in G[i]) for i in G}
            z=e+(D-1)*(b-1)+u*(D+b)-r
            v=z+m*(b-u)
            assert F(sum(aw[i] for i in H),h)==-z
            assert F(sum(aw[i] for i in T),l)==F(h,l)*v
            Var=sum((aw[i]+z)**2 for i in H)+sum((aw[i]-F(h,l)*v)**2 for i in T)
            total=D-1-a*b-(2*D-1+b-a)*u+r
            assert total*N==sum(ell.values())
            U=(D+b-1)*(b-u)**2+(D-a-1)*(b-u)*(a+u)-m*(a+u)*total+2*m*(a+u)*e
            assert h*U==sum(y*y for y in aw.values())+2*m*m*E
            extra=D*((2*b-1)*(a-1)+(b-1)+2*b*u)+(a-1)*b*(b-1)+(b*b-1)*u
            lhs=(r-1)*(a+u)*(b-u)
            rhs=z*z+(b-u)*extra+F(b-u,m*h)*(Var+2*m*m*E)
            assert lhs==rhs
            C['exact_ledgers']+=1
            if Var: C['positive_variance']+=1
            if E: C['positive_high_internal_leave_ledgers']+=1
            if u>=0:
                C['nonnegative_mean_controls']+=1
                assert r>=1
                if a+b>=3: assert 3*(r-1)>=D
                if r==1:
                    C['radius_one_controls']+=1
                    assert (a,b,u,e,E,Var)==(1,1,0,1,0,0)
                    assert D%4==3
                    assert all(len(L[i]&set(T))==1 and ell[i]==1 for i in H)
                    assert all(len(L[i]&set(H))==1 and ell[i]==2*D-3 for i in T)
                if a==b==1 and D%2==0:
                    # Integer parity lower bound, with exact excess decomposition.
                    assert all(ax[i]%2==1 for i in G)
                    parity_gap=-D*D*u*u+2*D*u-r*u*u-2*r*u-r+2*u+2
                    defects=sum(ax[i]**2-1 for i in H)+sum((ax[i]-2)**2-1 for i in T)
                    assert N*parity_gap+defects+8*E==0
                    C['odd_degree_parity_ledgers']+=1
                    if r==2:
                        C['radius_two_controls']+=1
                        if D>=4: assert u==0 and E==0 and defects==0
    # Parameter-only polynomial replay; no graph existence claimed.
    for D in (3,4,5,7,10,50,100,1000,10000):
        for a in range(1,min(D,6)):
            for b in range(1,7):
                for u in (F(0),F(1,7),F(b,2),F(7*b,8)):
                    for r in (-2,0,1,2,7,D):
                        for e in (F(0),F(1),F(5,3)):
                            m=a+b; z=e+(D-1)*(b-1)+u*(D+b)-r
                            T=D-1-a*b-(2*D-1+b-a)*u+r
                            U=(D+b-1)*(b-u)**2+(D-a-1)*(b-u)*(a+u)-m*(a+u)*T+2*m*(a+u)*e
                            extra=D*((2*b-1)*(a-1)+(b-1)+2*b*u)+(a-1)*b*(b-1)+(b*b-1)*u
                            assert (b-u)*(z*z-U)+(a+u)*(z+m*(b-u))**2==m*(z*z+(b-u)*((1-r)*(a+u)+extra))
                            assert extra>=0
                            if a+b>=3: assert 3*extra>=D*(a+u)
                            C['symbolic_parameter_checks']+=1
    # Balanced degrees D±1 at N=D², D even: pass elementary degree and handshake tests.
    for D in range(4,1002,2):
        N=D*D
        assert N%2==0 and (N*D)%2==0
        assert D*D-D+1<=N-1
        assert (D-2)*(D+1)<=N-1
        C['square_histogram_controls']+=1
    # Equality graph is at the H2 lower band, offset 0, k=2.
    G=equality_control(); assert is_c4_free(G)
    assert Counter(dict(G.degree()).values())=={4:5,2:5}
    assert 3**2<=len(G)<5**2
    C['radius_one_H2_positive_controls']=1
    return dict(sorted(C.items()))|{'passed':True}

if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True,indent=2))
