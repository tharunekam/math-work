"""Exact integer/rational audit of equal-degree odd leaf-star packing.
No numerical spectra, no randomized floating-point tests.
"""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json
import random
import networkx as nx


def c4free(g):
    return all(len(set(g[u]) & set(g[v])) <= 1 for u, v in combinations(g, 2))


def polarity(q):
    pts = [(1,x,y) for x in range(q) for y in range(q)] + [(0,1,x) for x in range(q)] + [(0,0,1)]
    g=nx.Graph(); g.add_nodes_from(range(len(pts)))
    g.add_edges_from((i,j) for i,j in combinations(range(len(pts)),2)
                     if sum(x*y for x,y in zip(pts[i],pts[j])) % q == 0)
    return g


def audit():
    c=Counter(); controls=[]; rng=random.Random(5522412)
    graphs=[g for g in nx.graph_atlas_g() if len(g) and c4free(g)]
    for q in (2,3,5,7,11):
        g=polarity(q); graphs.append(g)
        for _ in range(3):
            h=g.copy(); h.remove_edges_from([e for e in h.edges if rng.randrange(5)==0]); graphs.append(h)
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.star_graph(7),nx.windmill_graph(6,3)]
    # Cubic odd-degree leaves sharing a center: u_i-w is triangle-free; all
    # remaining neighbors are private. This is a genuine C4-free control.
    for r in (2,3,4,7,11):
        g=nx.Graph(); g.add_nodes_from(range(1+3*r))
        for i in range(r):
            u=1+3*i; g.add_edges_from([(0,u),(u,u+1),(u,u+2)])
        # This tree is a negative control for leave-degree-one (many uncovered pairs).
        graphs.append(g)
    # Afzaly–McKay C4-free extremal catalogue (n=19,40).
    records=[':R__@_bbC`CaD`EdFG_BgHIcEaFKiJKLeFIaCJ_HKnOP', ':R__@_bbC`CaD`EdFG_BgHIcEaFKiJKLeFIaCJ_HKbGL', ':R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP', ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKcEaFOkNOP', ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKbGaFOkNOP', ':g_O?KAFBAOOcGJ@BPOwa?BcAPSGHADbGoiKFFQ`_yADGQpg{bGECGw{fBEdGHCgT`aAlCcV`Baxa?RIEHGwkXa@b@iGKJExOkk[`@r`y?NHFX@[y^OO@HgvOGfsIIKLIgc[SeXNGCcKcRLfxH?i[O^', ':g_O?KAFBAOOcGJ@BPOwa?BcAPSGHADbGoiKFFQ`_yADGQpg{bGECGw{fBEdGHCgT`aAlCcV`Baxa?RIEHGwkXa@b@iGKJExOkk[`@r`y?NHFX@[y^OO@HgvOGfsIIKLIgc[SeXNGCcKcRLfwwgo\\Q^']
    graphs += [nx.from_sparse6_bytes(r.encode()) for r in records]
    for g in graphs:
        n=len(g); V=set(g); nb={v:set(g[v]) for v in V}; deg={v:len(nb[v]) for v in V}; d=min(deg.values())
        assert c4free(g)
        L={v:{w for w in V-{v} if not nb[v]&nb[w]} for v in V}; ell={v:len(L[v]) for v in V}
        b={v:len(nb[v]&L[v]) for v in V}
        c['graphs']+=1; c['irregular']+=int(len(set(deg.values()))>1)
        for D in sorted(set(deg.values())):
            if D%2==0: continue
            # Exclude reciprocal equal-degree pairs; this leaves a genuine disjoint center set.
            candidate={v for v in V if deg[v]==D and ell[v]==1}
            f={v:next(iter(L[v])) for v in candidate}
            F={v for v in candidate if f[v] not in candidate}
            markings=[F]
            if len(F)<=7:
                markings += [set(z) for j in range(1,len(F)) for z in combinations(sorted(F),j)]
            for S in markings:
                if not S: continue
                T={f[u] for u in S}; assert S.isdisjoint(T)
                c['nonempty_markings']+=1
                a={w:sum(f[u]==w for u in S) for w in T}; p=Q(len(S),n)
                for u in S:
                    assert nb[u]&T=={f[u]}
                for w in T:
                    assert nb[w]&S=={u for u in S if f[u]==w}
                    assert a[w] <= b[w] and a[w]<=ell[w]
                    c['centers']+=1; c['multiple_leaf_centers']+=int(a[w]>=2)
                s={v:len(nb[v]&S) for v in V}
                x={v:Q(int(v in S))-p for v in V}
                variance=sum((s[v]-p*deg[v])**2 for v in V)
                assert variance==sum((deg[v]-1)*x[v]**2 for v in V)+2*p*len(S)-p*p*sum(ell.values())
                assert sum((a[w]-p*deg[w])**2 for w in T)<=variance
                c['variance_checks']+=1
                for w in T:
                    if a[w]<=p*deg[w]:
                        cap=(a[w]+p*deg[w])/2
                        assert (a[w]-p*deg[w])**2>=a[w]*(p*deg[w]-cap)**2/cap
                        c['pointwise_weighted_cost_checks']+=1
                for cap in sorted(set(a.values())):
                    if not cap or any(a[w]>cap for w in T) or any(p*deg[w]<cap for w in T): continue
                    cost=sum(a[w]*(p*deg[w]-cap)**2/cap for w in T)
                    assert cost<=variance
                    c['weighted_cost_checks']+=1
                # Uniform-degree centers get the finite Cauchy packing bound.
                if len({deg[w] for w in T})==1:
                    g0=deg[next(iter(T))]
                    assert (len(S)-p*g0*len(T))**2<=len(T)*variance
                    c['packing_checks']+=1
                if d>=2 and d%2==0 and n==d*d+d//2+1 and set(deg.values())<={d,d+1} and D==d+1:
                    H={v for v in V if deg[v]==D}; K=d//2+1
                    for w in T&H:
                        assert ell[w]+len(nb[w]&H)==K
                        assert 2*a[w]<=K
                    c['actual_upper_band_checks']+=1
                    if len(controls)<8:controls.append(dict(n=n,d=d,F=len(S),H=len(H),groups=sorted(a.values())))
    # At finite d>=10000 and p_F>=.49, alpha is <=.52 by the high-row norm.
    # The following arithmetic checks cover the relevant boundary values and
    # every p,alpha on a rational grid of mesh 1/1000.
    for d in (10000,10002,20000,100000,1000000):
        K=Q(d,2)+1
        assert (Q(52,100)*(d+1)-K)**2>Q(5*d,2)
        assert Q(1,4)+Q(3,d)-Q(49,100)**2*Q(46,100)<Q(14,100)
        assert (Q(49,100)-Q(22,100))**2 >= Q(33,100)*Q(22,100)
        assert Q(49,100)-Q(14,33)>Q(1,20)
        c['finite_boundary_checks']+=1
        for i in range(490,521):
            p=Q(i,1000)
            for j in range(i,521):
                alpha=Q(j,1000)
                # In the exact budget H includes F; total leave degree /N = 3d/2 - 2d*alpha.
                V=(d-1)*p*(1-p)+p*(1-p)**2+(alpha-p)*p*p+2*p*p-p*p*d*(Q(3,2)-2*alpha)
                assert V<Q(14*d,100)
                c['finite_variance_grid']+=1
    # Limiting stability gap, in the q<=1/4 range.
    for i in range(251):
        q=Q(i,1000)
        gap=(Q(1,2)-q)**2-q/4
        assert gap==(Q(1,4)-q)*(1-q)
        assert gap>=Q(3,4)*(Q(1,4)-q)>=0
        c['stability_grid']+=1
    # The exact partner-packing bound in the saturated low-center regime:
    # c*(1/2)^2 - 1/2 + 1/(4c) <= 1/8 iff c in [1/2,2].
    for i in range(1,5001):
        z=Q(i,1000)
        assert ((z-1)**2<=z/2)==(Q(1,2)<=z<=2)
        c['packing_grid']+=1
    return {'counts':dict(c),'upper_band_positive_controls':controls,'all_passed':True}

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(audit(),sort_keys=True,indent=2))
