#!/usr/bin/env python3
"""Exact small-graph controls and finite sufficient certificates (no floating point)."""
from itertools import combinations
import json
import networkx as nx


def params(q,t,s):
    n=q*q+q+1-t; c=(t+1)*(q-t)+s
    S=(q+t+1)*c-(t+1)*n
    F=c*(c-1)-(2*t+1)*S-t*(t+1)*(n-c)-t*(n-2*c)
    return n,c,S,F


def coeff(t,s):
    a=(s-1)//(t+1)
    return (t+1)*(a*(a+1)-t*t)+2*(t-a)*(s-1)


def cert(q,t,s):
    n,c,S,F=params(q,t,s); M=t+s+4*s*(t+1); U=F-(M+4)*S
    a=(s-1)//(t+1); H=q-t
    W=F-H*H+(2*t-2*a-1)*(S-H)+a*(a+1)*c
    WC=F+2*t*q-q*q+(2*t-2*a-1)*(S-q)+a*(a+1)*(c-1)
    assert W-WC==(t-a)*(t-a-1)
    return (S>=0 and S<=s*q and q>=4*max(t,s) and q>2*M
            and q-M>s+(t+1)*M and 2*(q-M)**2>F+2*t*S
            and U>=4 and U*U+(t-3)*U>(q-2)*n and W<0),W


def check(G):
    n=len(G); g=dict(G.degree()); q=min(g.values()) if n else 0
    if q%2 or q<2 or max(g.values())>q+1: return None
    adj={v:set(G[v]) for v in G}; L={v:set() for v in G}
    for v,w in combinations(G,2):
        d=len(adj[v]&adj[w]);
        if d>1: return None
        if d==0: L[v].add(w); L[w].add(v)
    t=q*q+q+1-n
    if t<0: return None
    C={v for v in G if g[v]==q}; O=set(G)-C; c=len(C)
    s=c-(t+1)*(q-t)
    h={v:len(adj[v]&C) for v in G}; z={v:h[v]-(t+1)*(v in O) for v in G}
    assert all(x>=0 for x in z.values())
    S=sum(z.values()); T=sum(z[v] for v in C); n0,c0,S0,F=params(q,t,s)
    assert (n,c,S)==(n0,c0,S0)
    eO=sum(len(L[v]&O) for v in O)//2
    assert 2*eO==F+2*t*T-sum(x*x for x in z.values())
    p=sum(len(L[v])==1 and next(iter(L[v])) in O and len(L[next(iter(L[v]))])==1 for v in O)//2
    assert eO<=2*S+p
    if p>=2: assert (2*p)**2+(t-3)*2*p<=(q-2)*n
    for w in O: assert sum(z[v] for v in adj[w])==s-len(L[w]&C)+(t+1)*z[w]
    for v in G:
        if z[v]>s: assert (q-t-z[v])*(z[v]-s)<=(t+1)*S
    # Test the exact supporting-line upper bound whenever a fully C-neighboring vertex is present.
    supporting=0
    for v in G:
        if not adj[v]<=C: continue
        I=int(v in C); H=z[v]; R=S-H
        assert H==(q if I else q-t)
        for a in range(t+1):
            W=F+2*t*I*H-H*H+(2*t-2*a-1)*R+a*(a+1)*(c-I)
            assert 2*eO<=W
            supporting+=1
    return (n,q,t,s,len(O),supporting)


def polarity(p):
    # Prime-field projective polarity; enough for exact small positive controls.
    pts=[(1,y,z) for y in range(p) for z in range(p)]+[(0,1,z) for z in range(p)]+[(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        if sum(a*b for a,b in zip(pts[i],pts[j]))%p==0: G.add_edge(i,j)
    return G


def main():
    graphs=nx.graph_atlas_g(); graphs += [nx.cycle_graph(i) for i in range(3,7) if i!=4]
    G=polarity(2); graphs += [G]+[G.subgraph(set(G)-set(vs)).copy() for k in (1,2) for vs in combinations(G,k)]
    # Actual irregular controls at other (odd t) nearby orders exercise row identity too.
    controls=[x for G in graphs if (x:=check(G)) is not None]
    assert any(x[4]>0 for x in controls)
    assert any(x[2]==2 for x in controls)
    finite=[]; cases=0; coeff_checks=0; uniform_checks=0
    for t in range(2,102,2):
        good=[]; qmax=2
        for s in range(1,t*t+2,2):
            a=(s-1)//(t+1); P=coeff(t,s)
            # Compare exact expanded polynomial difference to independent coefficient formula.
            assert cert(2,t,s)[1]-cert(0,t,s)[1]==2*P
            b=t-a; r=s-1-a*(t+1)
            assert P==(t+1)*(t-b-b*b)+2*b*r
            coeff_checks+=1
            if P>=0: continue
            good.append(s); q=2
            uniform_q=100*(t+1)**5
            assert cert(uniform_q,t,s)[0]
            uniform_checks+=1
            while not cert(q,t,s)[0]: q*=2
            assert cert(q,t,s)[1]<0
            for j in (1,2,4): assert cert(q*j,t,s)[0]
            qmax=max(qmax,q); cases+=1
        assert good==list(range(1,max(good)+1,2))
        finite.append(dict(t=t,last_excluded_s=max(good),power_of_two_q_sufficient_for_all_listed_s=qmax))
        assert all(cert(qmax,t,s)[0] for s in good)
    sqchecks=0; dichchecks=0
    for a in range(31):
        for z in range(101):
            assert z*z>=(2*a+1)*z-a*(a+1); sqchecks+=1
    for t in range(2,10,2):
        for s in range(1,t*t+2,2):
            M=t+s+4*s*(t+1); q=8*M
            for z in range(q+1):
                if z<=s or (q-t-z)*(z-s)<=(t+1)*s*q:
                    assert z<=M or z>=q-M; dichchecks+=1
    print(json.dumps(dict(actual_controls=len(controls),irregular_controls=sum(x[4]>0 for x in controls),supporting_line_graph_checks=sum(x[5] for x in controls),distinct_controls=sorted(set(controls)),coefficient_checks=coeff_checks,finite_excluded_histograms=cases,uniform_threshold_checks=uniform_checks,integer_square_checks=sqchecks,dichotomy_checks=dichchecks,finite=finite),indent=2))

if __name__=='__main__': main()
