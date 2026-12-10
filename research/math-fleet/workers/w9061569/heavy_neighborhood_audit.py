#!/usr/bin/env python3
"""Exact heavy-neighborhood ledger regression and uniform exclusions."""
from itertools import combinations
import json
import networkx as nx


def params(q,t,s):
    n=q*q+q+1-t; c=(t+1)*(q-t)+s
    S=(q+t+1)*c-(t+1)*n
    F=c*(c-1)-(2*t+1)*S-t*(t+1)*(n-c)-t*(n-2*c)
    return n,c,S,F


def upper(q,t,s,b,I):
    n,c,S,F=params(q,t,s); u=t-b
    H=q-t*(1-I); m=q+1-I; K=t*t+t*(1-I)+1-s
    return F+2*t*I*H-H*H+(2*u-1)*(S-H)+b*(b+1)*(c-I)-u*(u-1)*m+2*u*K


def coefficient(t,s,b):
    u=t-b
    return t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u


def check(G):
    if not G: return None
    g=dict(G.degree()); q=min(g.values()); n=len(G)
    if q<2 or q%2 or max(g.values())>q+1: return None
    t=q*q+q+1-n
    if t<0: return None
    adj={v:set(G[v]) for v in G}; L={v:set() for v in G}
    for v,w in combinations(G,2):
        codegree=len(adj[v]&adj[w])
        if codegree>1: return None
        if codegree==0: L[v].add(w); L[w].add(v)
    C={v for v in G if g[v]==q}; O=set(G)-C; c=len(C)
    s=c-(t+1)*(q-t)
    z={v:len(adj[v]&C)-(t+1)*(v in O) for v in G}
    assert min(z.values())>=0
    S=sum(z.values()); T=sum(z[v] for v in C); e=sum(len(L[v]&O) for v in O)//2
    assert (n,c,S)==params(q,t,s)[:3]
    assert 2*e==params(q,t,s)[3]+2*t*T-sum(x*x for x in z.values())
    ledgers=0; heavyC=0; heavyO=0; positive_l=0; positive_defect=0
    for v in G:
        H=adj[v]
        if not H<=C: continue
        I=int(v in C); heavyC+=I; heavyO+=1-I
        R=O-{v}; C0=C-{v}-H
        ell=len(L[v]&O); r=sum(z[w] for w in R)
        assert sum(z[w] for w in H)==t*len(H)-(t*t+t*(1-I)+1-s)+ell
        for b in range(t+1):
            d=sum((z[w]-t)*(z[w]-t-1) for w in H)+sum((z[w]-b)*(z[w]-b-1) for w in C0)+sum(z[w]*(z[w]-1) for w in R)
            assert d>=0
            lhs=2*e+d+2*(t-b)*(ell+r)
            assert lhs==upper(q,t,s,b,I)
            assert upper(q,t,s,b,0)-upper(q,t,s,b,1)==2*t*(t-b)
            ledgers+=1; positive_l+=ell>0; positive_defect+=d>0
    return (n,q,t,s,len(O),ledgers,heavyC,heavyO,positive_l,positive_defect)


def polarity(p):
    pts=[(1,y,z) for y in range(p) for z in range(p)]+[(0,1,z) for z in range(p)]+[(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        if sum(a*b for a,b in zip(pts[i],pts[j]))%p==0: G.add_edge(i,j)
    return G


def main():
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(i) for i in range(3,12) if i!=4]
    G=polarity(2); graphs += [G]+[G.subgraph(set(G)-set(vs)).copy() for k in (1,2) for vs in combinations(G,k)]
    controls=[x for G in graphs if (x:=check(G)) is not None]
    assert any(x[6]>0 for x in controls) and any(x[7]>0 for x in controls)
    coefficient_checks=0; new_exclusions=0; uniform_checks=0; rows=[]
    for t in range(2,202,2):
        old=[]; new=[]; extra=[]; q=100*(t+1)**5
        for s in range(1,t*t+2,2):
            a=(s-1)//(t+1); b=max(0,(s-1-t)//t)
            P=(t+1)*(a*(a+1)-t*t)+2*(t-a)*(s-1)
            Q=coefficient(t,s,b)
            assert upper(2,t,s,b,0)-upper(0,t,s,b,0)==2*Q
            assert upper(2,t,s,b,0)-upper(2,t,s,b,1)==2*t*(t-b)
            coefficient_checks+=1
            if P<0: old.append(s)
            if Q<0:
                new.append(s)
                assert upper(q,t,s,b,0)<0
                uniform_checks+=1
                if P>=0: extra.append(s); new_exclusions+=1
        if t in (2,4,6,8,10,20,50,100,200): rows.append(dict(t=t,old_max=max(old),new_max=max(new),extra=extra))
    square_checks=0; boundary_checks=0; square_rows=[]
    for r in range(2,502,2):
        t=r*r; A=t*t+3*t//2-(t+1)*r; B=A+r//2; q=100*(t+1)**5
        assert A%2==0
        assert coefficient(t,A+1,t-r)<0
        for j in range(1,(r-2)//4+1):
            s=A+2*j+1; a=(s-1)//(t+1)
            assert (t+1)*(a*(a+1)-t*t)+2*(t-a)*(s-1)>=0
            assert coefficient(t,s,t-r)<0 and upper(q,t,s,t-r,0)<0
            square_checks+=1
        if B%2==0:
            s=B+1; b=t-r
            assert coefficient(t,s,b)==0
            constant=r*(3*r**3+6*r*r-3*r+2)//4
            assert upper(q,t,s,b,0)==constant==upper(0,t,s,b,0)
            boundary_checks+=1
        if r in (6,10,20,100,500): square_rows.append(dict(t=t,old_max=A+1,new_max=A+1+2*((r-2)//4),extra=(r-2)//4))
    print(json.dumps(dict(actual_controls=len(controls),irregular_controls=sum(x[4]>0 for x in controls),ledgers=sum(x[5] for x in controls),heavy_C=sum(x[6] for x in controls),heavy_O=sum(x[7] for x in controls),positive_l_ledgers=sum(x[8] for x in controls),positive_defect_ledgers=sum(x[9] for x in controls),coefficient_checks=coefficient_checks,uniform_checks=uniform_checks,new_exclusions=new_exclusions,square_checks=square_checks,boundary_checks=boundary_checks,rows=rows,square_rows=square_rows),sort_keys=True,indent=2))


if __name__=='__main__': main()
