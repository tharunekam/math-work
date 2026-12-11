#!/usr/bin/env python3
"""Exact graph and separating-profile audit for the two-cell square bound."""
from collections import Counter
from itertools import combinations
import json
import networkx as nx
try:
    from core_defect_transfer_audit import verts, rows_of, check_graph, field_graph
    from wrong_gap_pole_audit import field_cover
except ModuleNotFoundError:
    from erdos552_core_defect_transfer_audit import verts, rows_of, check_graph, field_graph
    from erdos552_wrong_gap_pole_audit import field_cover

counts=Counter(); controls=[]; separators=[]
def mask(S): return sum(1<<i for i in S)

def audit(rows,T,O,pole=None,label='atlas'):
    N=len(rows); t=len(T); eps=int(pole is not None)
    if not O:return
    k=rows[O[0]].bit_count(); u=t+1-k
    assert all(rows[v].bit_count()==k for v in O)
    cm,om=mask(T),mask(O)
    assert N==t+len(O)+eps and not(cm&om)
    if eps:assert not(rows[pole]&~cm)
    a={i:(rows[i]&cm).bit_count() for i in T}
    cells={i:mask(v for v in verts(rows[i]&om) if (rows[v]&cm).bit_count()==1) for i in T}
    n={i:cells[i].bit_count() for i in T}
    reach={}
    for i in T:
        R=0
        for v in verts(cells[i]):
            Rv=rows[v]&om
            assert Rv.bit_count()==k-1 and not(R&Rv)
            R|=Rv
        reach[i]=R
        assert R.bit_count()==n[i]*(k-1)
        assert all(not(R&cells[l]) for l in verts(rows[i]&cm))
    h=sum(not(rows[v]&cm) for v in O)
    r=sum((rows[v]&cm).bit_count()>=2 for v in O)
    q={i:k-n[i] for i in T}
    B=max(abs(x) for x in q.values())
    counts['markings']+=1
    for i,j in combinations(T,2):
        ai,aj=a[i],a[j]
        U=list(verts((rows[i]|rows[j])&cm)); c=ai+aj-len(U)
        assert c in (0,1)
        forbidden=0
        for l in U:forbidden|=cells[l]
        dom=om&~forbidden
        X=reach[i]&dom;Y=reach[j]&dom
        assert X.bit_count()>=n[i]*(k-1-aj+c)
        assert Y.bit_count()>=n[j]*(k-1-ai+c)
        assert (X&Y).bit_count()<=n[i]*n[j]
        lower=t+eps+n[i]*(k-1-aj+c)+n[j]*(k-1-ai+c)-n[i]*n[j]+sum(n[l] for l in U)
        assert N>=lower
        counts['pair_bounds']+=1
        if not c:continue
        exact=k*k+u-1+eps-q[i]*q[j]+aj*q[i]+ai*q[j]-sum(q[l] for l in U)
        assert exact==lower
        counts['shared_core_checks']+=1
        if h:counts['positive_hole_shared_core_checks']+=1
        if r:counts['positive_multi_shared_core_checks']+=1
        if eps:counts['pole_shared_core_checks']+=1
        if ai<=u and aj<=u:
            assert N>=k*k+u-1+eps-B*B-(4*u-1)*B
            counts['uniform_square_checks']+=1
            if min(q.values())>=0:
                assert N>=k*k+u-1+eps-B*B-(2*u-1)*B
                counts['nonnegative_defect_checks']+=1
        if not eps and not r and len({rows[l].bit_count() for l in T})==1:
            g=rows[i].bit_count(); jgap=k-g
            assert exact==k*k+u-1-jgap*jgap-(ai+aj-1)*jgap+ai*aj-sum(a[l] for l in U)
            counts['uniform_core_identity_checks']+=1
    if not r and not eps and u>=2 and max(a.values())<=u and len({rows[l].bit_count() for l in T})==1:
        g=rows[T[0]].bit_count(); j=k-g
        if 1<=j<=u-1:
            # Either a common core neighbor or the core is a matching.
            C=j*j+(2*u-1)*(j+u)
            assert N>=k*k-C
            counts['near_square_low_core_checks']+=1
    if label!='atlas':controls.append(dict(label=label,N=N,t=t,k=k,u=u,h=h,r=r,pole=eps,core_degrees=sorted(set(a.values()))))

def cycle_field(q,poly):
    # Take t labels over GF(q), delete both cross matchings associated
    # with the two core-cycle edges at each label, then insert that cycle.
    def mul(a,b):
        out=0
        while b:
            if b&1:out^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return out
    t=q-2; N=t*(q+1); rows=[0]*N
    def edge(a,b):
        assert a!=b
        rows[a]|=1<<b;rows[b]|=1<<a
    for i in range(t):
        edge(i,(i+1)%t)
        for y in range(q):
            v=t+i*q+y;edge(i,v)
            for j in range(t):
                if (j-i)%t in (1,t-1):continue
                w=t+j*q+(y^mul(i+1,j+1))
                if v<w:edge(v,w)
    return rows,list(range(t)),list(range(t,N))

def separator(t):
    assert t>=12 and t%4==0
    k=t-1;g=t-2;L=t//2
    core=nx.Graph();core.add_nodes_from(range(t));core.add_edges_from((i,(i+1)%L) for i in range(L));core.add_edges_from((i,i+1) for i in range(L,t,2))
    G=core.copy();cells={};N=t
    for i in range(t):
        n=g-core.degree(i); cells[i]=list(range(N,N+n));N+=n
        G.add_edges_from((i,v) for v in cells[i])
    for i in range(t):
        for j in range(i+1,t):
            if core.has_edge(i,j):continue
            A,B=cells[i],cells[j]
            if i<L<=j:B=B[:i]+B[i+1:] # one distinct omission at each large cell
            assert len(A)==len(B)
            G.add_edges_from(zip(A,B))
        C=cells[i] if i<L else cells[i][:L]
        assert len(C)%2==0
        G.add_edges_from(zip(C[::2],C[1::2]))
    rows=rows_of(G)
    assert all(G.degree(i)==g for i in range(t)) and all(G.degree(i)==k for i in range(t,N))
    # All cycles through the core and same-cell pair collisions excluded.
    for i in range(t):
        for j in range(N):
            if i!=j:assert (rows[i]&rows[j]).bit_count()<=1
        for x,y in combinations(cells[i],2):assert (rows[x]&rows[y]).bit_count()==1
    for i in range(t):
        for j in range(t):
            cm=mask(cells[j]);assert all((rows[x]&cm).bit_count()<=1 for x in cells[i])
    assert N==t*(g+1)-3*t//2 and N%2==0
    assert all(sum(G.degree(w)-1 for w in G[v])<=N-1 for v in G)
    i,j=0,2; ai=aj=2;U=set(core[i])|set(core[j]);assert len(U)==3
    lower=k*k-5;assert lower>N
    paths=sum((rows[x]&rows[y]).bit_count() for x in cells[i] for y in cells[j])
    assert paths>=len(cells[i])*len(cells[j])+lower-N
    counts['separators']+=1
    separators.append(dict(t=t,k=k,g=g,N=N,lower=lower,mandatory_excess=lower-N,actual_excess=paths-len(cells[i])*len(cells[j])))

def main():
    for G in nx.graph_atlas_g():
        N=len(G)
        if N<2:continue
        rows=rows_of(G)
        if not check_graph(rows):continue
        counts['atlas_graphs']+=1
        deg=[r.bit_count() for r in rows]
        for m in range(1,(1<<N)-1):
            T=list(verts(m));O=[i for i in range(N) if not(m>>i&1)]
            if len({deg[i] for i in O})==1:audit(rows,T,O)
            for p in O:
                V=[i for i in O if i!=p]
                if V and not(rows[p]&~m) and len({deg[i] for i in V})==1:audit(rows,T,V,p)
    for G in (nx.petersen_graph(),nx.heawood_graph()):
        rows=rows_of(G);assert check_graph(rows);N=len(rows);k=G.degree(0)
        for t in (k,k+1,k+2):
            for T in combinations(range(N),t):audit(rows,list(T),[i for i in range(N) if i not in T],label='cubic')
        counts['cubic_graphs']+=1
    for q,poly in ((8,11),(16,19),(32,37),(64,67)):
        rows,T,O=cycle_field(q,poly);assert check_graph(rows);audit(rows,T,O,label=f'cycle-GF({q})');counts['large_cycle_controls']+=1
    for q,poly in ((4,7),(8,11),(16,19),(32,37)):
        for matched in (False,True):
            rows,T,O,p=field_graph(q,poly,q-2,matched,q-2);assert check_graph(rows);audit(rows,T,O,p,label='field-pole');counts['field_pole_controls']+=1
        rows=field_cover(q,poly,True,False);t=q-2;assert check_graph(rows);audit(rows,list(range(t)),list(range(t,len(rows))),label='field-holes');counts['field_hole_controls']+=1
    for t in (12,16,20,32,64):separator(t)
    print(json.dumps(dict(passed=True,counts=dict(sorted(counts.items())),large_controls=[c for c in controls if c['label']!='cubic'],separators=separators),sort_keys=True,indent=2))
if __name__=='__main__':main()
