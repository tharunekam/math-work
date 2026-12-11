#!/usr/bin/env python3
"""Exact graph regression for the local hole-collision strengthening."""
import json
from collections import Counter
from itertools import combinations
import networkx as nx
try:
    from wrong_gap_pole_audit import verts,field_cover,polarity
except ModuleNotFoundError:
    from erdos552_wrong_gap_pole_audit import verts,field_cover,polarity

counts=Counter(); controls=[]

def ledger(rows,deg,core,ordinary,pole=-1):
    t=len(core); k=deg[ordinary[0]]; u=t+1-k
    assert all(deg[v]==k for v in ordinary)
    cm=sum(1<<i for i in core); a=[(row&cm).bit_count() for row in rows]
    H=[v for v in ordinary if a[v]==0]; P=[v for v in ordinary if a[v]==1]; M=[v for v in ordinary if a[v]>=2]
    hm=sum(1<<v for v in H); pm=sum(1<<v for v in P); mm=sum(1<<v for v in M); h=len(H)
    for v in P:
        i=(rows[v]&cm).bit_length()-1
        z=(rows[v]&hm).bit_count()
        E=sum(a[j]-1 for j in verts(rows[v]&mm))
        assert a[i]+E<=u+z
        counts['private_ledgers']+=1
    for i in core:
        cell=rows[i]&pm; n=cell.bit_count()
        if a[i]>u:
            assert n<=h
            if n: counts['positive_core_collision_checks']+=1
            assert all(rows[v]&hm for v in verts(cell))
        if n>h:
            assert a[i]<=u
            counts['large_cell_cap_checks']+=1
    for v in M:
        cell=rows[v]&pm; n=cell.bit_count()
        if a[v]-1>u:
            assert n<=h
            if n: counts['positive_multi_collision_checks']+=1
            assert all(rows[x]&hm for x in verts(cell))
        if n>h:
            assert a[v]-1<=u
            counts['large_multi_cap_checks']+=1
    return a,H,P,M,u

def audit(rows,label):
    n=len(rows); deg=[x.bit_count() for x in rows]; ell=[n-1]*n
    for i,j in combinations(range(n),2):
        c=(rows[i]&rows[j]).bit_count()
        if c>1:return False
        if c:ell[i]-=1;ell[j]-=1
    counts['C4_free_graphs']+=1
    if label in ('atlas','petersen','triangle_expansion_K4'):
        for mask in range(1,(1<<n)-1):
            S=list(verts(mask)); out=[i for i in range(n) if not mask>>i&1]
            if len({deg[v] for v in out})==1:
                ledger(rows,deg,S,out)
                counts['uniform_outside_markings']+=1
    if len(set(deg))<2 or min(deg)<2:return True
    for k in sorted(set(deg)):
        S=[i for i in range(n) if deg[i]!=k]; s=len(S)
        if s<2:continue
        out=[v for v in range(n) if deg[v]==k]; sm=sum(1<<i for i in S)
        a=[(r&sm).bit_count() for r in rows]; b0=n-1-k*(k-1)
        for l0 in set(ell[v] for v in out):
            Hgap=b0-l0
            if not Hgap:continue
            W=[i for i in S if deg[i]-k!=Hgap]; b=sum(ell[v]!=l0 for v in out)
            C=max(1,b,len(W),max(abs(x-s) for x in deg))
            if s<max(30*C,4*C+24,12):continue
            internal=[i for i in S if not any(a[v]==1 for v in verts(rows[i]&~sm))]
            h0=sum(a[v]==0 for v in out)
            heavy=[v for v in out if a[v]>=2 and a[v]>=s+1-k+h0+2]
            pole=internal+heavy; assert len(pole)<=1
            core=[i for i in S if i not in pole]; ordinary=[i for i in out if i not in pole]
            t=len(core); g=k+Hgap
            a2,H,P,M,u=ledger(rows,deg,core,ordinary,pole[0] if pole else -1); h=len(H)
            assert u>=0 and all(a2[i]<=u for i in core) and all(a2[v]<=u+1 for v in M)
            counts['full_core_caps']+=1
            if u==0:
                assert not M and all(a2[i]==0 for i in core)
                if pole:
                    p=deg[pole[0]]; assert p==t and n==t*g+1+h
                    counts['exact_full_pole_orders']+=1
                else:
                    assert n==t*(g+1)+h
                    counts['exact_no_pole_orders']+=1
                assert h!=1
                counts['exact_boundary_controls']+=1
                if h:counts['positive_hole_exact_orders']+=1
                controls.append(dict(label=label,N=n,t=t,k=k,g=g,h=h,pole=bool(pole),pole_degree=deg[pole[0]] if pole else None))
    return True

def main():
    for G in nx.graph_atlas_g():
        if len(G):audit([sum(1<<j for j in G[i]) for i in range(len(G))],'atlas')
    G=nx.petersen_graph()
    assert audit([sum(1<<j for j in G[i]) for i in range(len(G))],'petersen')
    ports=[(i,j) for i in range(4) for j in range(4) if i!=j]
    G=nx.Graph(); G.add_nodes_from(range(len(ports)))
    for a,(i,j) in enumerate(ports):
        for b,(k,l) in enumerate(ports):
            if a<b and (i==k or (i==l and j==k)): G.add_edge(a,b)
    assert audit([sum(1<<j for j in G[i]) for i in range(len(G))],'triangle_expansion_K4')
    for q,poly in [(4,7),(8,11),(16,19),(32,37),(64,67)]:
        for holes in (False,True):
            for pole in (False,True):
                assert audit(field_cover(q,poly,holes,pole),f'GF({q})'+('+holes' if holes else '')+('+internal_pole' if pole else ''))
    for q,poly in [(2,3),(4,7),(8,11),(16,19),(32,37)]:
        assert audit(polarity(q,poly),f'polarity_GF({q})')
    print(json.dumps(dict(counts=dict(sorted(counts.items())),controls=controls,passed=True),indent=2,sort_keys=True))
if __name__=='__main__': main()
