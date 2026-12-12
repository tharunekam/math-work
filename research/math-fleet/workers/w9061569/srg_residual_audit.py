"""Exact row-defect arithmetic and triangle-free-edge controls; no graph existence asserted for parameter candidates."""
import json, math
from collections import Counter
from itertools import combinations
import networkx as nx


def balanced_options(q, multiplicity):
    root=math.isqrt(q)
    if q==0: return [(0,0)]
    if root*root!=q: return [(0,0)] if multiplicity%2==0 else []
    return [(root*t,root**3*t) for t in range(-multiplicity,multiplicity+1,2)]


def trace_options(d,k,r,s,f):
    n=d*d-d+1+k; g=n-1-f
    return sorted({d**3+x3+y3 for x,x3 in balanced_options(d-1-r,f)
      for y,y3 in balanced_options(d-1+s,g)
      if d+x+y==0 and 0<=d**3+x3+y3<=n*(d-d%2) and (d**3+x3+y3)%6==0})


def run():
    cnt=Counter(); controls=[]
    # Actual graph controls, including irregular graphs for the triangle-free-edge parity ledger.
    for G in nx.graph_atlas_g()+[nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(9)]:
        if not len(G): continue
        V=list(G); nbr={v:set(G[v]) for v in V}
        pairs=list(combinations(V,2))
        if any(len(nbr[u]&nbr[v])>1 for u,v in pairs): continue
        B=nx.Graph(); B.add_nodes_from(V); B.add_edges_from((u,v) for u,v in G.edges() if not nbr[u]&nbr[v])
        assert all(B.degree(v)%2==G.degree(v)%2 for v in V)
        cnt['actual_graphs']+=1
        if all(G.degree(v)%2 for v in V):
            n=len(V); s=sum(B.degree(v)-1 for v in V)
            h=sum(B.degree(v)>1 for v in V)
            isolated=sum(len(C)==2 for C in nx.connected_components(B))
            assert 2*h<=s and 2*isolated>=n-2*h-s>=n-2*s
            cnt['all_odd_graphs']+=1
            if 2*isolated==n-2*s and s>0: cnt['tight_positive_surplus']+=1
            if n-2*s>0: cnt['positive_matching_lower_bound']+=1
        # Irregular row identity with the degree-deficit correction, at positive minimum degree.
        d0=min(map(len,nbr.values()))
        if d0>0:
            n0=len(V); k0=n0-1-d0*(d0-1)
            L0={v:set() for v in V}
            for u,v in pairs:
                if not nbr[u]&nbr[v]: L0[u].add(v);L0[v].add(u)
            t={v:k0-len(L0[v]) for v in V}
            assert all(t[v]==(d0-1)*(len(nbr[v])-d0)+sum(len(nbr[u])-d0 for u in nbr[v]) for v in V)
            for lam,mu in [(0,0),(max(0,k0-1),0),(0,1),(k0,k0)]:
                delta=k0*(k0-lam-1)-mu*d0*(d0-1)
                E1=0
                for v in V:
                    residual=[len(L0[v]&L0[u])-(lam if u in L0[v] else mu) for u in V if u!=v]
                    assert sum(residual)==delta-(k0-1-lam+mu)*t[v]-sum(t[w] for w in L0[v])
                    E1+=sum(map(abs,residual))
                if k0>=1: assert E1+3*k0*sum(t.values())>=n0*abs(delta)
                cnt['general_row_profiles']+=1
                if len({len(nbr[v]) for v in V})>1:cnt['irregular_row_profiles']+=1
        ds={len(nbr[v]) for v in V}
        if len(ds)!=1 or min(ds)==0: continue
        d=next(iter(ds)); n=len(V); L={v:set() for v in V}
        for u,v in pairs:
            if not nbr[u]&nbr[v]: L[u].add(v);L[v].add(u)
        k=n-1-d*(d-1); assert all(len(L[v])==k for v in V)
        C={(u,v):len(L[u]&L[v]) for u,v in pairs}
        tr3=2*sum(z for (u,v),z in C.items() if v in L[u]); assert tr3<=k**3+(d-1)*(n*k-k*k)
        cnt['regular_graphs']+=1
        if k==0:continue
        for lam in range(k):
            for mu in range(k+1):
                delta=k*(k-lam-1)-mu*d*(d-1)
                errors={v:0 for v in V}; rows={v:0 for v in V}
                for (u,v),z in C.items():
                    e=z-(lam if v in L[u] else mu)
                    for w in (u,v):errors[w]+=abs(e);rows[w]+=e
                assert all(rows[v]==delta and errors[v]>=abs(delta) for v in V)
                if mu==0 and lam==k-1: assert sum(errors.values())==2*(n*k*(k-1)-tr3)
                cnt['actual_row_profiles']+=1
                if sum(errors.values())==0:cnt['actual_exact_srg_profiles']+=1
    # Simultaneous progression m=2 mod 6. Check at thresholds and beyond, not just one offset.
    for j in range(101):
        a=4*j+3; c=(a-1)*(a-3)//8
        assert 8*c==(a-1)*(a-3)
        for shift in (0,1,7,100,10000):
            m=8*a**5+j+shift; m+=(2-m)%6; d=m-j
            n=m*m+m//2+1;k=n-1-d*(d-1); T=a*d-a-c
            assert 2*k==a*d+c and d>=8*a**5
            assert math.gcd(a*a,2*T)<=3
            cnt['simultaneous_orders']+=1
            for mu in {1,2,max(1,a*a//4),(a*a-1)//3,(a*a+2)//3,a*a,2*a*a}:
                if mu<1: continue
                # Nearest integral lambda to the zero-row-defect real target, plus endpoints.
                q,r=divmod(mu*d*(d-1),k)
                for lam in {0,k-1,max(0,k-1-q),max(0,k-2-q),k}:
                    delta=k*(k-lam-1)-mu*d*(d-1)
                    z=a*a*(k-lam-1)-2*mu*T; e=mu*c*(c+a)
                    assert a*a*delta==k*z-e
                    if 3*mu<a*a: assert z!=0 and 2*abs(e)<=k
                    else: assert mu*d*(d-1)>=k*k
                    assert 2*a*a*abs(delta)>=k
                    cnt['arithmetic_profiles']+=1
            assert 2*(n*k*(k-1)-(k**3+(d-1)*(n*k-k*k)))>=n*k
    # The previous scan's necessary SRG parameter survivors. No claim of realizability.
    profiles=[(0,0,3,3,0,1,1,2,5),(0,0,63,93,8,2,13,7,1395),
      (1,0,9,32,4,12,2,10,84),(1,0,22,77,22,9,17,4,99),
      (1,0,22,77,4,12,5,13,385),(1,0,148,518,13,12,23,22,10878),
      (2,0,40,224,28,28,14,14,884),(4,0,105,1014,33,91,13,71,10075),
      (5,0,77,912,64,132,10,78,5985),(6,1,27,403,132,155,8,31,868),
      (6,0,35,510,117,168,6,57,1530),(7,1,40,672,216,196,34,14,637),
      (8,0,57,1064,271,264,32,25,1848)]
    survivors=[]
    for j,eta,d,k,lam,mu,r,s,f in profiles:
        opts=trace_options(d,k,r,s,f); cnt['trace_profiles']+=1
        if opts: survivors.append(dict(j=j,eta=eta,d=d,k=k,trace3=opts))
        else:cnt['trace_profiles_excluded']+=1
    assert trace_options(63,93,13,7,1395)==[246960]
    S=4000*63-246960-4000
    assert S==1040 and (4000-2*S)//2==960
    # Positive SRG original graph controls for the spectral trace filter.
    for G,r,s,f in [(nx.petersen_graph(),1,2,5),(nx.hoffman_singleton_graph(),2,3,28)]:
        d=G.degree(0);n=len(G);k=n-1-d*(d-1)
        actual=2*sum(nx.triangles(G).values())
        assert actual in trace_options(d,k,r,s,f)
        controls.append([n,d,k,actual])
    return dict(counts=dict(sorted(cnt.items())), spectral_positive_controls=controls,
      trace_survivors=survivors, candidate_4000=dict(trace3=246960,triangle_free_edges=2520,
      degree_one_vertices_min=3480,isolated_edge_components_min=960))

if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
