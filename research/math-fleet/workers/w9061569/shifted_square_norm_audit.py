"""Exact rational interval controls for the G26 shifted-square norm cost.
Graph controls are actual C4-free graphs. Polynomial controls are not graph realizations.
No floating point or numerical eigensolver is used. Requires networkx and sympy.
"""
from fractions import Fraction as F
from math import isqrt
import json
import networkx as nx
import sympy as sp

X = sp.Symbol('x')
counts = dict(graphs=0, irregular=0, graph_factors=0, synthetic_factors=0,
              graph_checks=0, synthetic_checks=0, norms=0, shifted_square_checks=0,
              weighted_checks=0, truncated_checks=0, nonempty_truncations=0,
              tangent_checks=0, strict_new_cost_controls=0)

def frac(x):
    return F(int(x.p),int(x.q)) if hasattr(x,'p') else F(x)

def c4free(g):
    ns={v:set(g[v]) for v in g}
    return all(len(ns[u]&ns[v])<=1 for u in g for v in g if u<v)

def cycle_avoiding(n, forbidden):
    def rec(path, rem):
        if not rem:
            return path if tuple(sorted((path[-1],0))) not in forbidden else None
        for v in sorted(rem):
            if tuple(sorted((path[-1],v))) not in forbidden:
                result=rec(path+[v],rem-{v})
                if result is not None:return result
        return None
    path=rec([0],set(range(1,n)));assert path is not None
    g=nx.Graph();g.add_edges_from(zip(path,path[1:]+path[:1]));return g

def stack_layers(layers):
    n=len(layers[0]);g=nx.Graph();g.add_nodes_from(range(n*len(layers)))
    for i,layer in enumerate(layers):
        assert set(layer)==set(range(n))
        g.add_edges_from((i*n+u,i*n+v) for u,v in layer.edges())
    for i in range(len(layers)-1):
        assert not (set(map(lambda e:tuple(sorted(e)),layers[i].edges())) &
                    set(map(lambda e:tuple(sorted(e)),layers[i+1].edges())))
        g.add_edges_from((i*n+v,(i+1)*n+v) for v in range(n))
    assert c4free(g);return g

def controls():
    for g in nx.graph_atlas_g():
        if len(g)>=2 and nx.is_connected(g) and c4free(g):yield g
    p=nx.petersen_graph();c=cycle_avoiding(10,set(tuple(sorted(e)) for e in p.edges()))
    g=stack_layers([p,c]);yield g
    yield nx.disjoint_union(g,nx.star_graph(16))
    cover=nx.Graph();cover.add_nodes_from(range(2*len(g)))
    for u,v in g.edges():cover.add_edges_from([(u,v+len(g)),(v,u+len(g))])
    yield cover
    h=nx.heawood_graph();c2=cycle_avoiding(14,set(tuple(sorted(e)) for e in h.edges()))
    c1=cycle_avoiding(14,set(tuple(sorted(e)) for e in c2.edges()))
    g3=stack_layers([c1,c2,h]);yield g3
    yield nx.disjoint_union(g3,nx.star_graph(36))

def sqrt_bounds(d):
    den=10**12; a=isqrt(d*den*den)
    return F(a,den),F(a if a*a==d*den*den else a+1,den)

def interval_gap(a,b,c,d):
    return max(F(0),a-d,c-b)

def same_sign_factors(poly):
    for f,k in sp.factor_list(poly)[1]:
        f=sp.Poly(f,X)
        if f.degree()<2:continue
        iv=f.intervals(eps=sp.Rational(1,10**10))
        assert sum(m for _,m in iv)==f.degree()
        sign=1 if all(a>0 for (a,b),_ in iv) else -1 if all(b<0 for (a,b),_ in iv) else 0
        if not sign:continue
        bounds=[(frac(a),frac(b)) if sign==1 else (-frac(b),-frac(a)) for (a,b),m in iv]
        yield f,sign,bounds

def ledger(f,sign,iv,h,kind):
    # h is a rational reference, d=h*h. Root intervals are certified by SymPy.
    m=int(h);r=h-m;c=r*(1-r);n=len(iv)
    for k in (m,m+1):
        q=[int(f.eval(sign*(k+i))) for i in (-1,0,1)]
        assert all(q)
        assert q[1]**2>=1 and abs(q[0]*q[2])>=1
        counts['norms']+=2
        assert sum(interval_gap(a,b,F(k),F(k))**2 for a,b in iv)>=F(7,5)*n
        counts['shifted_square_checks']+=1
    near=[interval_gap(a,b,h,h)**2 for a,b in iv]
    assert sum(near)>=(F(7,5)-c)*n
    counts['weighted_checks']+=1;counts[kind+'_checks']+=1
    if sum(near)<(F(3,2)-c)*n+F(1,10**8):counts['strict_new_cost_controls']+=1
    # Test the finite truncation argument, including actual discarded roots.
    # A common log upper bound K for both polynomials x, |x-1| follows
    # from x, |x-1| <= 2**K and log(2)<=1. Use exact rational comparisons.
    K=1
    upper=max(max(abs(a-k),abs(b-k))**2+1 for a,b in iv for k in (m,m+1))
    while 2**K<upper:K+=1
    for R in (F(1),F(2),h/2):
        good=[(a,b) for a,b in iv if max(abs(a-h),abs(b-h))<=R]
        bad=n-len(good);counts['nonempty_truncations']+=bool(good and bad)
        low=(F(7,5)-c)*len(good)-F(7,5)*K*bad
        assert sum(interval_gap(a,b,h,h)**2 for a,b in good)>=low
        f_lo=sum(interval_gap(a*a,b*b,h*h,h*h)**2/(h*h) for a,b in good)
        if R<=2*h:assert f_lo>=4*(1-R/(2*h))**2*low
        counts['truncated_checks']+=1

for g in controls():
    assert c4free(g);counts['graphs']+=1
    deg=[d for _,d in g.degree()];counts['irregular']+=len(set(deg))>1
    poly=sp.Matrix([[int(g.has_edge(u,v)) for v in sorted(g)] for u in sorted(g)]).charpoly(X).as_poly()
    for f,s,iv in same_sign_factors(poly):
        counts['graph_factors']+=1
        for h in sorted({F(isqrt(min(deg))),F(isqrt(max(deg))),F(2*isqrt(min(deg))+1,2)}):
            if h>0:ledger(f,s,iv,h,'graph')

for h in (10,100,1000):
    for q in ((X-h)**2-(X-h)-1,(X-h)**2+(X-h)-1,
              (X-h)**2-5*(X-h)-1,(X-h)**3-(X-h)**2-2*(X-h)+1,
              (X-h)**3-3*(X-h)+1):
        for sign in (-1,1):
            p=sp.Poly(q.subs(X,sign*X),X).monic()
            for f,s,iv in same_sign_factors(p):
                counts['synthetic_factors']+=1
                for a in (F(h),F(h)+F(1,10),F(h)+F(1,2),F(h)+F(9,10)):
                    ledger(f,s,iv,a,'synthetic')

assert F(30,29)**27<=F(5,2) and F(30,29)**15<=F(5,3)
assert F(9,8)**6>=2
# Exact rational arithmetic of the two tangent-line bounds (not log sampling).
for i in range(1,10001):
    x=F(i,1000)
    if x==1:continue
    if x<1:
        upper=F(4,5)*(-F(9,10)+x/F(2,5)-1)+F(3,5)*(-F(1,2)+(1-x)/F(3,5)-1)
    else:
        upper=F(4,5)*(F(3,4)+x/2-1)+F(3,5)*(x-2)
    assert upper<=x-F(7,5);counts['tangent_checks']+=1

counts['passed']=True
print(json.dumps(counts,sort_keys=True,indent=2))
