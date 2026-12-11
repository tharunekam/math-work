#!/usr/bin/env python3
"""Exact regression for wrong-gap internal pole rigidity and core boundary.
Standalone; requires networkx only for small atlas controls.
"""
import json
from collections import Counter
from itertools import combinations
import networkx as nx

counts=Counter(); controls=[]

def verts(mask):
    while mask:
        z=mask&-mask; yield z.bit_length()-1; mask-=z

def audit(rows,label):
    n=len(rows); deg=[r.bit_count() for r in rows]
    ell=[n-1]*n
    for i,j in combinations(range(n),2):
        c=(rows[i]&rows[j]).bit_count()
        if c>1: return False
        if c: ell[i]-=1; ell[j]-=1
    counts['C4_free_graphs']+=1
    if min(deg)<2 or len(set(deg))==1: return True
    counts['irregular_min2_graphs']+=1
    for k in sorted(set(deg)):
        S=[i for i in range(n) if deg[i]!=k]; s=len(S)
        if s<2: continue
        sm=sum(1<<i for i in S); outside=[v for v in range(n) if deg[v]==k]
        a=[(r&sm).bit_count() for r in rows]
        H=[v for v in outside if a[v]==0]; h=len(H)
        P=[v for v in outside if a[v]==1]
        M=[v for v in outside if a[v]>=2]; r=len(M)
        assert sum(x*(x-1) for x in a)<=s*(s-1)
        if s>=12:
            assert sum(3*x>=s for x in a)<=11
            counts['high_marked_row_checks']+=1
        base=n-1-k*(k-1)
        for v in outside:
            assert ell[v]==base-sum(deg[j]-k for j in verts(rows[v]&sm))
            for i in verts(rows[v]&sm):
                assert a[v]>=a[i]+k-s-h
                counts['outside_transfer_checks']+=1
        for l0 in sorted(set(ell[v] for v in outside)):
            Hgap=base-l0
            if Hgap==0: continue
            W=[i for i in S if deg[i]-k!=Hgap]; w=len(W); wm=sum(1<<i for i in W)
            bad=[v for v in outside if ell[v]!=l0]; b=len(bad); bm=sum(1<<v for v in bad)
            assert h<=b
            counts['cover_profiles']+=1
            for i in W:
                out=list(verts(rows[i]&~sm)); vbad=[v for v in out if bm>>v&1]
                other=[v for v in out if not bm>>v&1 and (rows[v]&wm).bit_count()>1]
                pure=[v for v in out if not bm>>v&1 and (rows[v]&wm).bit_count()==1]
                assert len(vbad)<=b and len(other)<=w-1
                assert all((rows[v]&sm&~wm).bit_count()>=2 for v in pure)
                assert 2*len(pure)<=s-w
                assert 2*a[i]>=2*deg[i]-2*b-w-s+2
                counts['wrong_incidence_checks']+=1
                if pure: counts['positive_double_correct_checks']+=1
            C=max(1,b,w,max(abs(x-s) for x in deg))
            if s<max(30*C,4*C+24,12): continue
            counts['finite_threshold_profiles']+=1
            assert w<=1 and all(a[i]==deg[i] for i in W)
            assert h+r==b
            internal=[i for i in S if not any(a[v]==1 for v in verts(rows[i]&~sm))]
            assert len(internal)<=1 and all(a[i]==deg[i] for i in internal)
            assert set(W)<=set(internal)
            u=s+1-k
            heavy=[v for v in M if a[v]>=u+h+2]
            assert len(heavy)+len(internal)<=1
            assert all(a[v]==k for v in heavy)
            pole=(internal+heavy)
            core=[i for i in S if i not in pole]; t=len(core); cm=sum(1<<i for i in core)
            g=k+Hgap; assert all(deg[i]==g for i in core)
            assert t>=k-1
            L=[v for v in M if v not in pole]
            E=sum((rows[i]&cm).bit_count() for i in core)+sum(a[v]-1 for v in L)
            p=deg[pole[0]] if pole else 0
            assert n==t*(g+1)+h-E-(p-1)*len(pole)
            if W: counts['wrong_pole_threshold_controls']+=1
            if heavy: counts['outside_pole_threshold_controls']+=1
            if internal: counts['internal_pole_threshold_controls']+=1
            if t==k-1:
                D=max(0,t-g+h+len(L)+1,2*h+len(L)-1)
                if t>(h+1)*D:
                    counts['core_boundary_threshold_controls']+=1
                    assert 0<=E<=h
                    assert t*(g+1)-(p-1)*len(pole)<=n<=t*(g+1)-(p-1)*len(pole)+h
                    assert not heavy
                    if internal:
                        assert g>=t+2 and W==internal
                    if internal and h==0:
                        assert p==t and g%2==1 and n==t*g+1
                        counts['exact_wrong_pole_full_cover']+=1
            if label!='atlas': controls.append(dict(label=label,N=n,k=k,s=s,t=t,g=g,C=C,b=b,w=w,h=h,r=r,pole_type='internal' if internal else 'outside' if heavy else 'none',pole_degree=p,E=E,l0=l0,m=n-ell.count(l0)))
    return True

def field_cover(q,poly,holes=False,pole=False):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return r
    labels=list(range(1,q-1)); t=len(labels); n=t*(q+1); rows=[0]*n
    def edge(u,v):
        assert u!=v; rows[u]|=1<<v; rows[v]|=1<<u
    for i,x in enumerate(labels):
        for y in range(q):
            u=t+i*q+y; edge(i,u)
            for j,z in enumerate(labels):
                v=t+j*q+(y^mul(x,z))
                if u<v: edge(u,v)
    if holes:
        t0=q-1; r=mul(t0,t0); rows.extend([0,0]); edge(n,n+1)
        for i,x in enumerate(labels):
            j=next(j for j,z in enumerate(labels) if mul(x,z)==r)
            u=t+i*q; v=t+j*q+r
            assert rows[u]>>v&1
            rows[u]^=1<<v; rows[v]^=1<<u
            edge(u,n); edge(t+i*q+r,n+1)
    if pole:
        p=len(rows); rows.append(0)
        for i in range(t): edge(i,p)
    return rows

def polarity(q,poly):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return r
    T=[[mul(x,y) for y in range(q)] for x in range(q)]
    points=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    rows=[0]*len(points)
    for i,(a,b,c) in enumerate(points):
        for j in range(i+1,len(points)):
            x,y,z=points[j]
            if T[a][x]^T[b][y]^T[c][z]==0:
                rows[i]|=1<<j; rows[j]|=1<<i
    return rows

def main():
    for G in nx.graph_atlas_g():
        if len(G): audit([sum(1<<j for j in G[i]) for i in range(len(G))],'atlas')
    for q,poly in [(4,7),(8,11),(16,19),(32,37),(64,67)]:
        for holes in (False,True):
            for pole in (False,True):
                assert audit(field_cover(q,poly,holes,pole),f'GF({q})'+('+holes' if holes else '')+('+internal_pole' if pole else ''))
    for q,poly in [(2,3),(4,7),(8,11),(16,19),(32,37)]:
        assert audit(polarity(q,poly),f"polarity_GF({q})")
    # Exact finite threshold arithmetic, independent of graph examples.
    for C in range(1,101):
        s=max(30*C,4*C+24,12)
        assert 3*(s-10*C)>=2*s
        assert 2*(s-C)-22-2*C>s+1
        assert 2*s-6*C>s+1
        assert s-4*C-1>0
        counts['scalar_threshold_checks']+=1
    print(json.dumps(dict(counts=dict(sorted(counts.items())),controls=controls,passed=True),indent=2,sort_keys=True))
if __name__=='__main__': main()
