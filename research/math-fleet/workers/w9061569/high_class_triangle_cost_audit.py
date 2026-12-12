"""Exact audit for the high-class HLL triangle cost. Python 3 + networkx."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import json
import random
import networkx as nx


def c4free(g):
    return all(len(set(g[u]) & set(g[v])) <= 1 for u,v in combinations(g,2))


def polarity(p):
    vs=[(1,x,y) for x in range(p) for y in range(p)]+[(0,1,x) for x in range(p)]+[(0,0,1)]
    g=nx.Graph();g.add_nodes_from(range(len(vs)))
    g.add_edges_from((i,j) for i,j in combinations(range(len(vs)),2) if sum(x*y for x,y in zip(vs[i],vs[j]))%p==0)
    return g


def audit():
    c=Counter(); positive=[]; rng=random.Random(5522411)
    graphs=[g for g in nx.graph_atlas_g() if len(g) and c4free(g)]
    for p in (2,3,5,7,11):
        g=polarity(p);graphs.append(g)
        for _ in range(3):
            h=g.copy();h.remove_edges_from([e for e in h.edges if rng.randrange(5)==0]);graphs.append(h)
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.windmill_graph(6,3)]
    for g in graphs:
        assert c4free(g)
        n=len(g); V=set(g); nb={v:set(g[v]) for v in V}; deg={v:len(nb[v]) for v in V}; d=min(deg.values())
        L={v:{w for w in V-{v} if not nb[v]&nb[w]} for v in V}; ell={v:len(L[v]) for v in V}
        b={v:sum(not nb[v]&nb[w] for w in nb[v]) for v in V}
        tris=[(u,v,w) for u in sorted(V) for v in sorted(nb[u]) if u<v for w in sorted(nb[u]&nb[v]) if v<w]
        c['graphs']+=1;c['irregular']+=int(len(set(deg.values()))>1)
        markings=[{v for v in V if deg[v]>d}]
        if n<=7: markings += [set(z) for j in range(n+1) for z in combinations(sorted(V),j)]
        else: markings += [set(rng.sample(sorted(V),rng.randrange(n+1))) for _ in range(12)]
        for H in markings:
            T=V-H;p=F(len(H),n);s={v:len(nb[v]&H) for v in V}
            a=Counter();inc=Counter(); good=[]
            for tri in tris:
                hs=set(tri)&H
                if len(hs)==1:
                    w=next(iter(hs));u,v=sorted(set(tri)-H);a[w]+=1;inc[u]+=1;inc[v]+=1;good.append((u,v))
            assert len(good)==sum(a.values())
            assert len(good)==len(set(good))
            for w in H:
                assert deg[w] <= 2*s[w]+b[w]+2*a[w]
                assert b[w]<=ell[w] and (deg[w]-b[w])%2==0
                c['local_high_rows']+=1
                c['local_sharp']+=int(deg[w]==2*s[w]+b[w]+2*a[w])
            for v in T: assert inc[v]<=s[v]
            f={v:F(int(v in H))-p for v in V}
            W=sum((s[v]-p*deg[v])**2 for v in V)
            assert W==sum((deg[v]-1)*f[v]**2 for v in V)-sum(f[v]*f[w] for v in V for w in L[v])
            RH=sum(ell[v] for v in H); total=sum(ell.values()); HH=sum(len(L[v]&H) for v in H)
            assert sum(f[v]*f[w] for v in V for w in L[v])==p*p*total-2*p*RH+HH
            # Arbitrary real target p*d replaced by exact rational target; only
            # low-degree vertices get compared to their true centered row.
            Wlow=sum((s[v]-p*deg[v])**2 for v in T)
            cost={v:(F(s[v])-p*deg[v])**2/s[v] if s[v] else F(0) for v in T}
            assert sum(cost[u]+cost[v] for u,v in good)<=Wlow<=W
            c['markings']+=1;c['HLL_triangles']+=len(good)
            if good:c['positive_HLL_markings']+=1
            if H=={v for v in V if deg[v]>d} and d>=1 and n==d*d+d//2 and set(deg.values())<={d,d+1} and H:
                t=d//2
                for w in H:
                    assert ell[w]+s[w]==t
                    assert deg[w]+ell[w]<=2*a[w]+2*t
                    assert a[w]>=1
                c['actual_nearest_band_controls']+=1
                if len(positive)<10:positive.append({'n':n,'d':d,'h':len(H),'HLL':len(good)})
                for u,v in good:
                    assert b[u]+b[v]+s[u]+s[v]<=n-1-d*(d-1)+1
    # Complete rational grid for the normalized weighted cost.
    for ip in range(49,52):
        p=F(ip,100)
        for i in range(1,52):
            for j in range(1,53-i):
                x,y=F(i,100),F(j,100)
                cost=(x-p)**2/x+(y-p)**2/y
                assert cost >= (x+y-2*p)**2/(x+y)>=F(2,5)
                c['weighted_cost_checks']+=1
    for i in range(490,511):
        p=F(i,1000)
        for d in (10000,10001,20000,100000,1000000):
            assert F(5,2)*d <= (F(d,50))**2
            R=p*(F(1,2)-p)+F(1,50)*p*(1-p)
            assert R<=F(1,100)
            k=d+d//2-1
            assert F(k,d)>=F(149,100)
            U=p*(1-p)-p*p*(F(k,d)-2*p)+2*p*F(1,100)
            assert U <= F(3,20)
            assert p-F(3,8)>=F(1,10)
            c['finite_threshold_checks']+=1
    # Saturating limiting profile passes the inherited variance and third-edge tests.
    p=F(1,2); x=F(1,2); rho=(1-p)*x
    var=p*(1-p)*x*x
    assert var >= (rho+p-F(3,4))*(1-rho)
    assert (1-p)*(1-x)==p*p
    assert 2*(1-p)*(1-x)==p
    # Triangle incidence matrix ordered by low, high.
    M=[[F(0),F(1,4)],[F(1,4),F(1,4)]]
    assert all(0<=M[i][j]<=F(1,4) for i in range(2) for j in range(2))
    return {'passed':True,'counts':dict(sorted(c.items())),'actual_nearest_band_controls':positive,'limiting_profile':{'high_mass':'1/2','b_low_over_d':'1/2','b_high_over_d':'0','variance':str(var),'old_partner_capacity_tight':True},'finite_bad_low_vertices_lower':'N/(10*d)'}

if __name__=='__main__': print(json.dumps(audit(),sort_keys=True,indent=2))
