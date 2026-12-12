"""Exact audit for triangle-edge slot inequality (no floating point)."""
import json, itertools
from fractions import Fraction
import networkx as nx

def audit(G):
    n=len(G); vs=list(G); ns={v:set(G[v]) for v in vs}
    if any(len(ns[v]&ns[w])>1 for v,w in itertools.combinations(vs,2)): return None
    g={v:len(ns[v]) for v in vs}; d=min(g.values()); R=max(g.values())-d
    r={v:g[v]-d for v in vs}; k=n-1-d*(d-1)
    leave={v:{w for w in vs if w!=v and not ns[v]&ns[w]} for v in vs}
    b={v:len(ns[v]&leave[v]) for v in vs}; S={v:sum(r[w] for w in ns[v]) for v in vs}
    assert all(len(leave[v])+S[v]+(d-1)*r[v]==k for v in vs)
    rows=edges=tri=eq=nontrivial=0
    for v in vs:
        U=ns[v]
        mate={u:next(iter(ns[u]&U),None) for u in U}
        P={u:ns[u]-U-{v} for u in U}
        union=set().union(*P.values()) if P else set()
        H=set(vs)-U-union-{v}
        assert sum(map(len,P.values()))==len(union)
        for u in U:
            m=mate[u]; allowed=U-{u,m}; s=len(P[u])
            assert s==g[u]-1-(m is not None)
            e={w:sum(len(ns[x]&P[w]) for x in P[u]) for w in allowed}
            h=sum(len(ns[x]&H) for x in P[u])
            assert all(e[w]<=min(s,len(P[w])) for w in allowed)
            assert h<=len(H)
            assert len(leave[u])-b[u]==sum(len(P[w])-e[w] for w in allowed)+len(H)-h
            gap=sum(max(0,len(P[w])-s) for w in allowed)
            assert len(leave[u])-b[u]>=gap
            rows+=1; nontrivial+=gap>0
            if m is not None:
                assert b[u]+b[v]+S[u]+S[v]<=k+r[u]*r[v]+r[m]
                tri+=1;eq+=b[u]+b[v]+S[u]+S[v]==k+r[u]*r[v]+r[m]
            edges+=1
    q={v:g[v]-b[v] for v in vs}
    assert 2*sum(q[v]*(b[v]+S[v]) for v in vs)<=(k+R*R+R)*sum(q.values())
    if d>0 and R==0:
        rho=Fraction(sum(b.values()),n*d)
        var=Fraction(sum(z*z for z in b.values()),n*d*d)-rho*rho
        assert var>=(rho-Fraction(k,2*d))*(1-rho)
    return dict(rows=rows,edges=edges,triangle_orientations=tri,tight_triangle=eq,nontrivial_cell=nontrivial,irregular=int(R>0),regular=int(R==0),triangle_rich=int(sum(q.values())>sum(b.values())),positive_triangle=int(tri>0))

def polarity(q):
    V=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    G=nx.Graph();G.add_nodes_from(V)
    for u,v in itertools.combinations(V,2):
        if sum(x*y for x,y in zip(u,v))%q==0:G.add_edge(u,v)
    return G

def main():
    graphs=[g for g in nx.graph_atlas_g() if len(g)>0]
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph()]
    graphs += [polarity(q) for q in (2,3,5,7,11)]
    for q in (3,5,7):
        G=polarity(q)
        for j in range(3):
            H=G.copy();H.remove_edges_from(list(G.edges())[j::17]);graphs.append(H)
    total={}; n=0
    for G in graphs:
        ans=audit(G)
        if ans is not None:
            n+=1
            for k,v in ans.items():total[k]=total.get(k,0)+v
    total['graphs']=n
    # The explicit interval proof uses only rational inequalities.
    d0=20000
    assert Fraction(5,8)/(Fraction(1,40)**2*d0)==Fraction(1,20)
    assert Fraction(27,50)-Fraction(1,20)==Fraction(49,100)
    assert 2*(Fraction(17,50)+Fraction(9,20)-Fraction(1,40))==Fraction(153,100)
    assert Fraction(153,100)*d0>Fraction(3,2)*d0+1
    assert Fraction(5,2*d0)<Fraction(1,50)**2
    assert Fraction(49,100)-Fraction(1,50)>Fraction(7,20)
    # Coarse degree/triangle row conditions pass at this limiting profile.
    p=Fraction(9,20); lo=Fraction(17,50); hi=Fraction(1,50); beta=Fraction(3,2)
    assert 2*p<=beta and lo<=beta-p and hi<=beta-p-1
    total['profile']={'high_mass':str(p),'low_triangle_free_fraction':str(lo),'high_triangle_free_fraction':str(hi),'global_triangle_free_fraction':str((1-p)*lo+p*hi),'threshold':d0}
    print(json.dumps(total,sort_keys=True,indent=2))

if __name__=='__main__':main()
