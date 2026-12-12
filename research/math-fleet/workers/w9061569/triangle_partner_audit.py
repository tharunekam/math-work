"""Exact graph controls for triangle partner-set capacity. Python 3, networkx."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import json, random
import networkx as nx


def c4free(G):
    nbr = {v:set(G[v]) for v in G}
    return all(len(nbr[u]&nbr[v]) <= 1 for u,v in combinations(G,2))


def polarity(p):
    vs = [(1,x,y) for x in range(p) for y in range(p)] + [(0,1,x) for x in range(p)] + [(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(len(vs)))
    G.add_edges_from((i,j) for i,j in combinations(range(len(vs)),2) if sum(a*b for a,b in zip(vs[i],vs[j]))%p==0)
    return G


def audit():
    rng=random.Random(5522401)
    count=Counter()
    graphs=[g for g in nx.graph_atlas_g() if len(g) and c4free(g)]
    for p in (2,3,5,7,11):
        g=polarity(p); graphs.append(g)
        for _ in range(3):
            h=g.copy(); h.remove_edges_from([e for e in h.edges if rng.randrange(5)==0]); graphs.append(h)
    graphs.extend([nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(3),nx.windmill_graph(6,3)])
    for G in graphs:
        assert c4free(G)
        count['graphs']+=1; count['irregular']+=int(len(set(dict(G.degree()).values()))>1)
        vs=set(G); n=len(vs); nbr={v:set(G[v]) for v in vs}
        tris=[(u,v,w) for u,v in G.edges for w in nbr[u]&nbr[v] if u<v<w]
        # nx.Graph edge iteration need not be ordered; recompute canonically.
        tris=[(u,v,w) for u in sorted(vs) for v in sorted(nbr[u]) if u<v for w in nbr[u]&nbr[v] if v<w]
        te={frozenset(e) for tri in tris for e in combinations(tri,2)}
        assert len(te)==3*len(tris)
        q={v:sum(2 for t in tris if v in t) for v in vs}
        sets=[set(s) for k in range(n+1) for s in combinations(vs,k)] if n<=7 else [set(rng.sample(sorted(vs),rng.randrange(n+1))) for _ in range(100)]
        for S in sets:
            T=vs-S; a=Counter(len(S.intersection(tri)) for tri in tris)
            qs=sum(q[v] for v in S); qt=sum(q[v] for v in T)
            et=G.subgraph(T).number_of_edges(); eis=sum(e<=S for e in te)
            assert qs==2*(a[1]+2*a[2]+3*a[3]); assert eis==a[2]+3*a[3]
            assert qs<=2*et+4*eis
            count['all_set_ledgers']+=1
            if eis==0:
                P={v for tri in tris if S.intersection(tri) for v in tri if v not in S}
                partner_edges=[frozenset(set(tri)-S) for tri in tris if S.intersection(tri)]
                assert all(len(e)==2 and e<=P and e in te for e in partner_edges)
                assert len(partner_edges)==len(set(partner_edges))
                ep=G.subgraph(P).number_of_edges(); qp=sum(q[v] for v in P)
                assert qs==2*len(partner_edges)
                assert qs<=2*ep and 2*qs<=qp
                count['partner_ledgers']+=1
                count['positive_partner_ledgers']+=int(qs>0)
                count['sharp_edge_capacity']+=int(qs>0 and qs==2*ep)
                count['proper_partner_sets']+=int(qs>0 and P!=T)
    # Exact limiting pair-transport controls. Matrix entries are ordered incidences / Nd.
    profiles={
        'regular': ([F(3,5),F(1,5),F(1,5)], [F(9,10),F(7,10),F(2,5)], [0,0,0],
                    [[0,0,F(3,50)],[0,F(1,25),F(1,50)],[F(3,50),F(1,50),F(1,25)]], [0],[2]),
        'irregular': ([F(3,5),F(2,5)], [F(31,50),F(1,25)], [0,1],
                      [[0,F(57,250)],[F(57,250),F(39,250)]], [0],[1])}
    out={}
    for label,(p,x,r,M,S,T) in profiles.items():
        a=sum(p[i]*r[i] for i in range(len(p))); rho=sum(p[i]*x[i] for i in range(len(p)))
        var=sum(p[i]*(x[i]-rho)**2 for i in range(len(p)))
        assert var >= (rho+a-F(3,4))*(1-rho)
        for i in range(len(p)):
            assert x[i]<=F(3,2)-r[i]-a
            assert sum(M[i])==p[i]*(1-x[i])
            for j in range(len(p)):
                assert M[i][j]==M[j][i] and 0<=M[i][j]<=p[i]*p[j]
                assert not M[i][j] or x[i]+x[j]+2*a<=F(3,2)
        high=[i for i in range(len(p)) if x[i]+a>F(3,4)]
        assert all(x[i]>=sum(p[j] for j in high) for i in high)
        s=sum(p[i]*(1-x[i]) for i in S); t=sum(p[i] for i in T)
        qt=sum(p[i]*(1-x[i]) for i in T)
        assert s>t*t
        if label=='regular': assert 2*s==qt
        out[label]={'alpha':str(a),'rho':str(rho),'variance':str(var),'S_triangle_incidence':str(s),'partner_edge_capacity':str(t*t),'partner_triangle_incidence':str(qt),'gap':str(s-t*t)}
    for d in range(200,10001):
        # M >= d/8 required by the regular profile but M^2 <= 5d/2.
        assert F(d*d,64)>F(5*d,2)
        count['regular_threshold_checks']+=1
    for d in range(2000,10001):
        assert F(60,d)<=F(3,100)
        assert F(d*d,625)>F(5*d,2)
        lower=F(57,100)*F(37,100)
        upper=F(43,100)**2*(1+F(1,d))+F(43,100)*F(1,25)
        assert lower>upper
        count['irregular_threshold_checks']+=1
    return {'passed':True,'counts':dict(sorted(count.items())),'profiles':out}

if __name__=='__main__': print(json.dumps(audit(),sort_keys=True,indent=2))
