"""Exact integer checks of approximate twin transfer and leave-clique dispersion.
Run: python erdos552_approx_twin_dispersion_audit.py
Requires networkx. Atlas plus explicit cubic and characteristic-two field graphs.
"""
import itertools as it
import json
from collections import Counter
import networkx as nx

counts=Counter()
examples={}

def audit_graph(G, designated=None):
    n=len(G)
    if n<2: return
    G=nx.convert_node_labels_to_integers(G,ordering='default')
    V=set(G)
    A={v:set(G[v]) for v in G}
    if any(len(A[u]&A[v])>1 for u,v in it.combinations(V,2)): return
    d=min(map(len,A.values()))
    if d<1: return
    r={v:len(A[v])-d for v in V}
    L={v:{w for w in V-{v} if not A[v]&A[w]} for v in V}
    counts['graphs']+=1
    counts['irregular_graphs']+=int(any(r.values()))
    if designated is None:
        Tlist=[set(T) for T in nx.enumerate_all_cliques(nx.Graph([(v,w) for v in V for w in L[v] if not r[v] and not r[w]])) if len(T)>=2]
    else:
        Tlist=[set(T) for T in designated]
    low=[v for v in V if not r[v]]
    # Full pair test for small graphs; on large explicit controls use fixed pairs in cells.
    pairs=it.combinations(low,2) if designated is None else (pair for T in Tlist[:3] for pair in it.islice(it.combinations(sorted(T),2),24))
    for v,w in pairs:
        lam=-int(w in L[v]); P=A[v]-A[w]; Q=A[w]-A[v]
        Zminus=(L[w]-L[v])-{v,w}; Zplus=(L[v]-L[w])-{v,w}
        assert not any(A[u]&Zplus for u in P)
        assert not any(A[u]&Zminus for u in Q)
        for S,R,Z in [(P,Q,Zminus),(Q,P,Zplus)]:
            mass=0
            for u in S:
                delta=len(A[u]&Z); mass+=delta
                assert r[u]+len(L[u]&R)==-lam+delta
                counts['private_row_transfers']+=1
                counts['positive_private_defects']+=int(delta>0)
                counts['positive_private_surpluses']+=int(r[u]>0)
                counts['cross_leave_degree_over_one']+=int(len(L[u]&R)>1)
            assert mass<=len(Z)
            if lam==-1: assert mass==len(Z)
        counts['approx_pair_checks']+=1
        if Zminus or Zplus:
            counts['nonexact_true_pairs' if lam==-1 else 'nonexact_false_pairs']+=1
    if designated is None:
        marks=(set(T) for size in range(2,len(low)+1) for T in it.combinations(low,size))
    else:
        marks=(set(T)-{T[0]}|{x} for T in designated[:3] for x in sorted(V-set(T))[:8])
    for T in marks:
        t=len(T); U=set().union(*(A[i] for i in T)); H=V-U; h=len(H)
        mult={x:len(A[x]&T) for x in U}
        collision=t*d-len(U)
        E=sum(j not in L[i] for i,j in it.combinations(T,2))
        assert collision==sum(c-1 for c in mult.values()) and 0<=collision<=E
        assert E==sum(c*(c-1)//2 for c in mult.values())
        assert h==n-t*d+collision
        sw=sum(mult[x]*r[x] for x in U); sh=sum(r[x] for x in H)
        k={x:len(L[x]&T) for x in V-T}
        b={x:len(A[x]&H) for x in V-T}
        for x in V-T:
            m=sum(mult[u]-1 for u in A[x]&U)
            assert k[x]==t-d-r[x]+b[x]-m
        ell=n-d*(d-1)-t; a=max(t-d,0)
        assert sum(k.values())==t*ell-sw+2*E
        assert sum(b.values())==h*d+sh
        q=sum(z*(z-1) for z in k.values())
        cap=a*(a-1)*(n-t)+2*a*(h*d+sh)+h*(h-1)
        assert q<=cap
        rows={i:L[i]-T for i in T}
        dist=sum(len(rows[i]^rows[j]) for i,j in it.combinations(T,2))
        assert dist==(t-1)*(t*ell-sw+2*E)-q
        K=max(len((L[i]|{i})^(L[j]|{j})) for i,j in it.combinations(T,2))
        assert t*(t-1)*(2*ell-K)-2*(t-1)*sw+4*(t-1)*E<=2*cap
        assert a*d+h==n-d*d+max(d-t,0)*d+collision
        counts['general_set_ledgers']+=1
        counts['positive_general_collisions']+=int(collision>0)
        counts['strict_collision_vs_pairs']+=int(collision<E)
        counts['positive_weighted_surplus']+=int(sw>0)
        counts['general_nonclique']+=int(E>0)
    for T in Tlist:
        t=len(T); assert all(not r[i] for i in T)
        assert all(j in L[i] for i,j in it.combinations(T,2))
        U=set().union(*(A[i] for i in T)); H=V-U; h=len(H)
        assert len(U)==t*d
        a=max(t-d,0); c=max(d-t,0)
        k={x:len(L[x]&T) for x in V-T}
        b={x:len(A[x]&H) for x in V-T}
        for x in V-T:
            assert k[x]==t-d-r[x]+b[x]
            assert k[x]<=a+b[x]
            if k[x]>0 and c: assert b[x]>=k[x]+c
        ell=n-d*(d-1)-t
        S=sum(r[u] for u in U); SH=sum(r[u] for u in H)
        assert sum(k.values())==t*ell-S
        assert sum(b.values())==h*d+SH
        q=sum(z*(z-1) for z in k.values())
        B=sum(z*(z-1) for z in b.values())
        cap=a*(a-1)*(n-t)+2*a*(h*d+SH)+h*(h-1)
        assert B<=h*(h-1)
        assert q<=cap
        if c: assert q+2*c*sum(k.values())+c*(c-1)*sum(z>0 for z in k.values())<=h*(h-1)
        rows={i:L[i]-T for i in T}
        dist=sum(len(rows[i]^rows[j]) for i,j in it.combinations(T,2))
        assert q==2*sum(len(rows[i]&rows[j]) for i,j in it.combinations(T,2))
        assert dist==(t-1)*(t*ell-S)-q
        K=max(len(rows[i]^rows[j]) for i,j in it.combinations(T,2))
        assert t*(t-1)*(2*ell-K)-2*(t-1)*S<=2*cap
        if t==d:
            assert q<=h*(h-1)
            assert (d-1)*(2*h*d-2*S-K*d)<=2*h*(h-1)
            if not any(r.values()) and h<d:
                assert any(not rows[i]&rows[j] for i,j in it.combinations(T,2))
                assert K==2*h
                counts['regular_exact_diameter']+=1
                if h>0: examples.setdefault('positive_regular_mid_square',{'n':n,'d':d,'h':h,'T':sorted(T),'diameter':K,'edges':sorted([list(e) for e in G.edges])})
        if not any(r.values()) and t>=d:
            assert q<=cap
            counts['regular_t_ge_d']+=1
        if d%2==0:
            Z={x for x,z in k.items() if 0<z<t}
            assert len(T&U)<=len(Z&U)
            assert n>=t*(d+1)-len(Z&U)
            counts['even_matched_cell_parity']+=1
            counts['positive_matched_cell_parity']+=int(bool(T&U))
        counts['clique_dispersion_ledgers']+=1
        counts['positive_overlap']+=int(q>0)
        counts['positive_exterior_surplus']+=int(SH>0)
        counts['positive_cell_surplus']+=int(S>0)
        counts['positive_submax_shift']+=int(c>0)
        counts['tight_pair_budget']+=int(q==cap)
        if t==d and S>0 and h>0 and q>0:
            examples.setdefault('irregular_positive_overlap',{'n':n,'d':d,'h':h,'T':sorted(T),'surplus':S,'overlap_twice':q,'diameter':K,'edges':sorted([list(e) for e in G.edges])})

def gf_mult(a,b,q,mod):
    s=0
    while b:
        if b&1: s^=a
        b>>=1; a<<=1
        if a&q: a^=mod
    return s

def field_control(q,mod,d):
    # Nonzero field labels, q vertices per label. All original degrees d.
    G=nx.Graph(); G.add_nodes_from(range(d*q))
    for i in range(d):
        for j in range(i,d):
            p=gf_mult(i+1,j+1,q,mod)
            for y in range(q): G.add_edge(i*q+y,j*q+(y^p))
    return G,[list(range(i*q,(i+1)*q)) for i in range(d)]

for G in nx.graph_atlas_g(): audit_graph(G)
# Genuine cubic positive h=1 control.
G=nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)])
audit_graph(G)
for q,mod in [(4,7),(8,11),(16,19),(32,37)]:
    for d in [q-1,q-2,max(2,q-3)]:
        G,Ts=field_control(q,mod,d); audit_graph(G,Ts)
        counts['field_controls']+=1
# Scalar midband arithmetic: compare actual lower bound for regular maximum clique
# with the trivial upper distance 2*ell; no claim of realizability.
for j in range(8):
    for d in range(16,600):
        for eta in (0,1):
            n=(d+j)**2+(d+j)//2+eta
            t,h=divmod(n,d); a=t-d
            if a<0: continue
            ell=n-d*(d-1)-t
            cap=a*(a-1)*(n-t)+2*a*h*d+h*(h-1)
            assert cap>=0
            if a==0 and h<d: assert cap<d*(d-1)
            counts['midband_arithmetic_profiles']+=1
assert counts['positive_private_defects'] and counts['nonexact_true_pairs'] and counts['nonexact_false_pairs']
assert counts['positive_general_collisions'] and counts['strict_collision_vs_pairs']
assert counts['positive_cell_surplus'] and counts['positive_overlap'] and counts['regular_exact_diameter']
print(json.dumps({'counts':dict(sorted(counts.items())), 'examples':examples},sort_keys=True,indent=2))
