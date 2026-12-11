#!/usr/bin/env python3
"""Exact C4-free core/cell transfer and first excess-core-size checks.
Standalone; NetworkX only supplies small graph controls.
"""
from collections import Counter
from itertools import combinations
import json
import networkx as nx

counts = Counter()
examples = {}
large = []

def verts(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit

def rows_of(G):
    return [sum(1 << j for j in G[i]) for i in range(len(G))]

def check_graph(rows):
    n = len(rows)
    for i, row in enumerate(rows):
        assert row >> n == 0 and not (row >> i & 1)
        assert all(rows[j] >> i & 1 for j in verts(row))
    return all((rows[i] & rows[j]).bit_count() <= 1 for i,j in combinations(range(n),2))

def record(key, profile):
    counts[key] += 1
    examples.setdefault(key,profile)

def check(rows, core, ordinary, pole=None, label='atlas'):
    # Every ordinary vertex has degree k; a pole, if supplied, only meets core.
    n = len(rows); t = len(core)
    assert t and ordinary
    deg = [row.bit_count() for row in rows]
    k = deg[ordinary[0]]; u = t+1-k
    assert all(deg[v] == k for v in ordinary)
    cm = sum(1<<i for i in core)
    assert set(core).isdisjoint(ordinary)
    assert t+len(ordinary)+(pole is not None)==n
    if pole is not None:
        assert not(rows[pole] & ~cm)
    a = [(row & cm).bit_count() for row in rows]
    H = [v for v in ordinary if a[v]==0]
    P = [v for v in ordinary if a[v]==1]
    M = [v for v in ordinary if a[v]>=2]
    h,r = len(H),len(M)
    hm,pm,mm = (sum(1<<v for v in S) for S in (H,P,M))
    cells = {i:rows[i]&pm for i in core}
    size = {i:cells[i].bit_count() for i in core}
    owner = {v:(rows[v]&cm).bit_length()-1 for v in P}
    D = sum(a[i] for i in core)
    E = D+sum(a[z]-1 for z in M)
    p = deg[pole] if pole is not None else 0
    profile = dict(label=label,N=n,t=t,k=k,u=u,h=h,r=r,D=D,pole=p,
                   core_degrees=sorted(set(deg[i] for i in core)))
    counts['markings'] += 1
    assert D%2 == 0
    # Cell sizes and the order ledger hold even with nonconstant core degrees.
    assert n == sum(deg[i]+1 for i in core)+h-E-(p-1)*(pole is not None)
    for i in core:
        assert size[i] == deg[i]-a[i]-(rows[i]&mm).bit_count()-(pole is not None and bool(rows[i]>>pole&1))
    for z in M:
        F = {i for i in core if a[i]+a[z]-1>u}
        private = list(verts(rows[z]&pm))
        I = {owner[v] for v in private}
        assert len(I)==len(private) # at most one neighbor per cell
        bad = [v for v in private if owner[v] in F]
        assert all(rows[v]&hm for v in bad)
        assert len(bad)<=h # each hole has at most one common neighbor with z
        assert len(F)+len(private)<=t+h
        assert len(private)>=k-a[z]-h-r+1
        assert len(F)<=u+a[z]+2*h+r-2
        counts['transfer_checks'] += 1
        if F: record('positive_high_sets',profile)
        if bad: record('positive_collision_holes',profile)
        if len(F)==u+a[z]+2*h+r-2: record('tight_transfer_checks',profile)
    caps = u>=0 and all(a[i]<=u for i in core) and all(a[z]<=u+1 for z in M)
    if caps and M:
        A=max(a[z] for z in M)
        f=sum(a[i]+A-1>u for i in core)
        B=u+1-A
        assert D<=B*t+(A-1)*f
        assert E<=B*t+(A-1)*(u+A+2*h+2*r-2)
        counts['degree_budget_checks'] += 1
        if A==u+1:
            record('saturated_multi_checks',profile)
            if D: record('saturated_multi_positive_core',profile)
        if u==1 and pole is None and len(profile['core_degrees'])==1:
            g=profile['core_degrees'][0]
            assert t*(g+1)-1-h-2*r<=n<=t*(g+1)+h-r
            record('first_excess_multi_order_checks',profile)
            if h==0 and r==1: record('first_excess_single_multi_checks',profile)
    if pole is not None:
        W=list(verts(rows[pole])); Wm=rows[pole]; q=t-p; U=[i for i in core if not (Wm>>i&1)]
        assert all((rows[i]&Wm).bit_count()<=1 for i in core+ordinary)
        D_W=sum((rows[i]&Wm).bit_count() for i in W)
        X=sum((rows[i]&Wm).bit_count() for i in U)
        D_U=sum((rows[i]&(cm&~Wm)).bit_count() for i in U)
        assert D_W<=p and X<=q and D==D_W+2*X+D_U
        if caps:
            assert D_U+X<=u*q and D<=t+u*q
            counts['pole_degree_budget_checks']+=1
            if D: record('positive_pole_core_edges',profile)
        if p==t:
            assert not M and D<=t
            record('full_pole_matching_checks',profile)
    if u==1 and h==r==0 and all(size.values()):
        assert all(a[i]<=1 for i in core)
        for i in core:
            if a[i]==1:
                mate=next(verts(rows[i]&cm))
                assert all(not(rows[v]&cells[mate]) for v in verts(cells[i]))
                assert all((rows[v]&cells[i]).bit_count()==1 for v in verts(cells[i]))
                assert size[i]%2==0
                counts['saturated_cell_parity_checks']+=1
        if len(profile['core_degrees'])==1:
            g=profile['core_degrees'][0]
            if pole is None:
                if g%2==0: assert D==0
                assert n==t*(g+1) or n%2==0
                if t>=2 and g>=1 and n>2:
                    assert n%2==0 or (n%t==0 and n>t)
                    record('no_pole_composite_checks',profile)
                    if D: record('no_pole_positive_matching_checks',profile)
            else:
                for i in core:
                    if a[i]: assert bool(rows[pole]>>i&1)==(g%2==0)
                if g%2:
                    assert D<=t-p
                    assert t*g+1<=n<=t*g+(t-p)+1
                else:
                    assert D<=p
                if p==t and g%2: assert D==0 and n==t*g+1
                record('pole_parity_checks',profile)
                if D: record('pole_positive_matching_parity',profile)
    if label!='atlas': large.append(profile)

def field_graph(q,poly,t,matched,pole):
    # Characteristic two private-cell construction. Reduce ordinary degree
    # by one everywhere: delete within-cell matchings in unmatched cells;
    # delete the cross-cell matching for each newly inserted core edge.
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1; a<<=1
            if a&q:a^=poly
        return r
    labels=list(range(1,t+1)); n=t*(q+1)
    rows=[0]*(n+(pole is not None))
    mate={}
    if matched:
        assert t%2==0
        for i in range(0,t,2):mate[i]=i+1;mate[i+1]=i
    def edge(i,j):
        assert i!=j
        rows[i]|=1<<j;rows[j]|=1<<i
    for i,x in enumerate(labels):
        if i in mate and i<mate[i]: edge(i,mate[i])
        for y in range(q):
            v=t+i*q+y;edge(i,v)
            forbidden=mate.get(i,i)
            for j,z in enumerate(labels):
                if j==forbidden:continue
                w=t+j*q+(y^mul(x,z))
                if v<w:edge(v,w)
    if pole is not None:
        for i in range(pole):edge(i,n)
    return rows,list(range(t)),list(range(t,n)),n if pole is not None else None

def main():
    for G in nx.graph_atlas_g():
        n=len(G)
        if n<2:continue
        rows=rows_of(G)
        if not check_graph(rows):continue
        counts['atlas_graphs']+=1
        deg=[r.bit_count() for r in rows]
        for mask in range(1,(1<<n)-1):
            core=list(verts(mask));out=[i for i in range(n) if not mask>>i&1]
            if len({deg[v] for v in out})==1:check(rows,core,out)
            for pole in out:
                ordinary=[i for i in out if i!=pole]
                if ordinary and not (rows[pole]&~mask) and len({deg[v] for v in ordinary})==1:
                    check(rows,core,ordinary,pole)
    ports=[(i,j) for i in range(4) for j in range(4) if i!=j]
    G=nx.Graph(); G.add_nodes_from(range(len(ports)))
    for x,(i,j) in enumerate(ports):
        for y,(k,l) in enumerate(ports):
            if x<y and (i==k or (i==l and j==k)): G.add_edge(x,y)
    for G,label in [(G,'triangle_expansion_K4'),(nx.petersen_graph(),'petersen'),(nx.heawood_graph(),'heawood')]:
        rows=rows_of(G); assert check_graph(rows)
        k=G.degree(0); n=len(G)
        for t in (k-1,k,k+1):
            for core in combinations(range(n),t):
                check(rows,list(core),[i for i in range(n) if i not in core],label=label)
        counts['cubic_controls']+=1
    for q,poly in [(4,7),(8,11),(16,19),(32,37),(64,67)]:
        t=q-2
        for matched in (False,True):
            for p in (None,t,t-1):
                rows,core,ordinary,pole=field_graph(q,poly,t,matched,p)
                assert check_graph(rows)
                check(rows,core,ordinary,pole,f'GF({q})-'+('matching' if matched else 'independent')+f'-pole-{p}')
                counts['large_field_controls']+=1
        rows,core,ordinary,pole=field_graph(q,poly,q-1,False,None)
        assert check_graph(rows)
        check(rows,core,ordinary,pole,f'GF({q})-odd-core-independent')
        counts['large_field_controls']+=1
    # The product-window exclusion is exact integer arithmetic. For any
    # fixed B and error K, N=m^2+floor(m/2) (rounded up to odd) avoids
    # all products (m+a)(m+b)+e when |a|,|b|<=B, |e|<=K, m large.
    for B in range(1,21):
        K=2*B*(B+1)+B+1
        m=2*(B*B+K+3)
        N=m*m+m//2
        if N%2==0:N+=1
        for a in range(-B,B+1):
            for b in range(-B,B+1):
                assert abs(N-(m+a)*(m+b))>K
                counts['midband_product_exclusions']+=1
    # Retain counts, exact witness profiles, and the largest field family.
    print(json.dumps(dict(passed=True,counts=dict(counts),examples=examples,
                          field_controls=[x for x in large if 'GF(64)' in x['label']]),sort_keys=True,indent=2))

if __name__=='__main__':main()
