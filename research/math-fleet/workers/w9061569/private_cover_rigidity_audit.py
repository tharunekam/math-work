#!/usr/bin/env python3
"""Exact graph and scalar checks of private-cover boundary rigidity."""
import json
from collections import Counter
from itertools import combinations
import networkx as nx

counts=Counter(); controls=[]

def audit(rows, label):
    n=len(rows); deg=[r.bit_count() for r in rows]
    if any((rows[i]&rows[j]).bit_count()>1 for i,j in combinations(range(n),2)): return
    counts['C4_free_graphs']+=1
    if len(set(deg))!=2: return
    counts['two_degree_graphs']+=1
    for g0 in sorted(set(deg)):
        S=[i for i in range(n) if deg[i]!=g0]; s=len(S); g1=deg[S[0]]
        if s+1!=g0: continue
        mask=sum(1<<i for i in S); outside=[i for i in range(n) if not (mask>>i&1)]
        if not outside: continue
        a=[(r&mask).bit_count() for r in rows]
        P=[i for i in outside if a[i]==1]; H=[i for i in outside if a[i]==0]; M=[i for i in outside if a[i]>=2]; h=len(H)
        Pmask=sum(1<<i for i in P); Hmask=sum(1<<i for i in H); Mmask=sum(1<<i for i in M)
        cells={i:[v for v in P if rows[v]>>i&1] for i in S}
        if h: counts['positive_hole_profiles']+=1
        if M: counts['positive_multi_profiles']+=1
        counts['boundary_profiles']+=1
        for v in P:
            i=(rows[v]&mask).bit_length()-1
            z=(rows[v]&Hmask).bit_count()
            E=sum(a[u]-1 for u in M if rows[v]>>u&1)
            assert a[i]+E<=z
            counts['private_row_checks']+=1
            if a[i]+E>0: counts['nonzero_private_budget']+=1
        p={v:(rows[v]&Pmask).bit_count() for v in M}
        z={v:(rows[v]&Hmask).bit_count() for v in M}
        assert sum(a[i]*len(cells[i]) for i in S)+sum((a[v]-1)*p[v] for v in M)<=h*s
        counts['weighted_capacity_checks']+=1
        low=[v for v in M if a[v]<=h+1]; heavy=[v for v in M if a[v]>=h+2]
        for v in H:
            assert (rows[v]&Hmask).bit_count()>=1+sum(a[u]-1 for u in M if rows[v]>>u&1)
            counts['hole_row_checks']+=1
        assert h!=1
        for v in M:
            assert p[v]>=s+2-2*a[v]-2*h
            if v in heavy: assert p[v]==0
            else: assert p[v]>=s-4*h
            counts['multi_neighbor_checks']+=1
        E= sum(a[i] for i in S)+sum(a[v]-1 for v in M)
        assert n==s*(g1+1)+h-E
        for v in P:
            ell=n-1-s*g0-(g1-g0)
            assert ell==(s-1)*(g1-s)+h-E and ell>=0
        if h==0:
            assert not M
            counts['no_hole_no_multi']+=1
            if all(cells.values()):
                assert all(a[i]==0 and len(cells[i])==g1 for i in S)
                assert g1%2==0 and g1>s
                counts['exact_cover_controls']+=1
        B=abs(g1-s)
        if s>=(h+2)*(B+4*h+3):
            counts['large_threshold_controls']+=1
            assert not heavy and len(low)<=h and all(cells.values())
            L=sum(a[i] for i in S)+sum(a[v]-1 for v in low)
            assert 0<=L<=h
            assert s*(g1+1)<=n<=s*(g1+1)+h
            assert g1>=s
            if g1==s:
                assert not heavy and s%2==0 and (n-s*(s+1))%2==0 and 2<=n-s*(s+1)<=h
        if label!='atlas': controls.append(dict(label=label,N=n,s=s,g0=g0,g1=g1,holes=h,multi=len(M),heavy=len(heavy),internal_twice=sum(a[i] for i in S),threshold=s>=(h+2)*(B+4*h+3)))

def field_cover(q,poly,holes=False):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return r
    labels=list(range(1,q-1)); s=len(labels); n=s*(q+1); rows=[0]*n
    def edge(u,v):
        assert u!=v; rows[u]|=1<<v; rows[v]|=1<<u
    for i,x in enumerate(labels):
        for y in range(q):
            u=s+i*q+y; edge(i,u)
            for j,z in enumerate(labels):
                v=s+j*q+(y^mul(x,z))
                if u<v: edge(u,v)
    if holes:
        t0=q-1; r=mul(t0,t0); rows.extend([0,0]); edge(n,n+1)
        for i,x in enumerate(labels):
            j=next(j for j,z in enumerate(labels) if mul(x,z)==r)
            u=s+i*q; v=s+j*q+r
            assert rows[u]>>v&1
            rows[u]^=1<<v; rows[v]^=1<<u
            edge(u,n); edge(s+i*q+r,n+1)
    return rows

for graph in nx.graph_atlas_g():
    if graph.number_of_nodes(): audit([sum(1<<j for j in graph[i]) for i in range(len(graph))],'atlas')
for q,poly in [(4,0b111),(8,0b1011),(16,0b10011),(32,0b100101),(64,0b1000011)]:
    audit(field_cover(q,poly),f'GF({q})')
    audit(field_cover(q,poly,True),f'GF({q})+2holes')
# Exact symbolic threshold inequalities; these are not graph controls.
for h in range(21):
    for B in range(11):
        s=(h+2)*(B+4*h+3)
        assert s>6*h+2 and s>4*h*(h+1) and s>6*h+3
        assert s-2*B-2*h-2>1
        assert (s-B-h-1)*(s-B-2*h-1)>h*s
        C=max(B+2*h+1,4*h)
        assert s>(h+1)*C and s>3*h
        counts['exact_threshold_checks']+=1
        for e in range(h+1):
            for g1 in range(s-B,s+B+1):
                N=s*(g1+1)+h-e; assert s*(g1+1)<=N<=s*(g1+1)+h
                ell=(s-1)*(g1-s)+h-e
                if ell>=0: assert g1>=s
                for b in range(1,2*h+1):
                    a=s+1-b
                    assert a+s+1-2*h>s and a+s-4*h>s
                    counts['heavy_neighbor_exclusions']+=1
                counts['light_scalar_band_checks']+=1
for graph in [nx.petersen_graph(),nx.heawood_graph(),nx.dodecahedral_graph()]:
    rows=[sum(1<<j for j in graph[i]) for i in range(len(graph))]; s=2
    for S in combinations(range(len(graph)),s):
        mask=sum(1<<i for i in S); a=[(r&mask).bit_count() for r in rows]
        H=[i for i in range(len(rows)) if i not in S and a[i]==0]; P=[i for i in range(len(rows)) if i not in S and a[i]==1]; M=[i for i in range(len(rows)) if i not in S and a[i]>=2]
        for v in P:
            i=(rows[v]&mask).bit_length()-1
            assert a[i]+sum(a[u]-1 for u in M if rows[v]>>u&1)<=sum(rows[v]>>u&1 for u in H)
        for v in H:
            assert sum(rows[v]>>u&1 for u in H)>=1+sum(a[u]-1 for u in M if rows[v]>>u&1)
        if M: counts['positive_multi_regular_markings']+=1
        counts['regular_marking_checks']+=1
print(json.dumps(dict(counts=dict(sorted(counts.items())),controls=controls,passed=True),sort_keys=True,indent=2))
