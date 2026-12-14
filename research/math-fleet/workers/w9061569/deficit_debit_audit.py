"""Exact rational interval controls for the G26 full deficit debit.
Graph controls are actual C4-free graphs. Polynomial controls are not graph realizations.
No floating point or numerical eigensolver is used. Requires networkx and sympy.
"""
from fractions import Fraction as F
from math import isqrt
import json
import networkx as nx
import sympy as sp

X = sp.Symbol('x')
counts = dict(graphs=0, irregular=0, graph_one_sign_factors=0,
              graph_checks=0, graph_positive_deficit_checks=0,
              synthetic_factors=0, synthetic_checks=0,
              synthetic_positive_deficit_checks=0, norms=0,
              unscaled_checks=0, finite_scale_checks=0, scalar_checks=0,
              tangent_checks=0, endpoint_checks=0)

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

def ledger(f,sign,iv,d,kind):
    h0,h1=sqrt_bounds(d);m=isqrt(d);r0,r1=h0-m,h1-m
    cmin=min(r0*(1-r0),r1*(1-r1))
    for a in (m,m+1):
        assert abs(int(f.eval(sign*a)))>=1;counts['norms']+=1
    # Full one-sign factor, with no principal omission. Lower interval bounds
    # on f and scale correction, upper bounds on the deficit, upper bound on RHS cost.
    f_lo=[interval_gap(a*a,b*b,F(d),F(d))**2/d for a,b in iv]
    E_lo=sum(max(F(0),v-1) for v in f_lo)
    D_hi=sum(max(F(0),1-v) for v in f_lo)
    err_lo=8*sum(interval_gap(a,b,h0,h1) for a,b in iv)/h1
    lhs=(3-4*cmin)*len(iv)+3*D_hi
    assert lhs<=E_lo+err_lo,(f,d,lhs,E_lo+err_lo)
    counts['finite_scale_checks']+=1;counts[kind+'_checks']+=1
    counts[kind+'_positive_deficit_checks']+=bool(D_hi)
    # Unscaled energy has no scale error: rational half-integer reference h.
    for h in (F(m),F(2*m+1,2)):
        r=h-int(h);c=r*(1-r)
        f_lo=[4*interval_gap(a,b,h,h)**2 for a,b in iv]
        E_lo=sum(max(F(0),v-1) for v in f_lo)
        D_hi=sum(max(F(0),1-v) for v in f_lo)
        assert (3-4*c)*len(iv)+3*D_hi<=E_lo,(f,h)
        counts['unscaled_checks']+=1

for g in controls():
    assert c4free(g);counts['graphs']+=1
    deg=[d for _,d in g.degree()];counts['irregular']+=len(set(deg))>1
    poly=sp.Matrix([[int(g.has_edge(u,v)) for v in sorted(g)] for u in sorted(g)]).charpoly(X).as_poly()
    for f,s,iv in same_sign_factors(poly):
        counts['graph_one_sign_factors']+=1
        for d in sorted({min(deg),max(deg),max(1,min(deg)-1)}):
            if d>0:ledger(f,s,iv,d,'graph')

for h in (10,100,1000):
    for k in (2,3,5,8,13):
        for q in ((X-h)**2-k*(X-h)-1, (X-h)**3-(X-h)**2-2*(X-h)+1):
            for sign in (1,-1):
                p=sp.Poly(q.subs(X,sign*X),X).monic()
                for f,s,iv in same_sign_factors(p):
                    counts['synthetic_factors']+=1
                    for d in (h*h,h*h+1,h*h+h):ledger(f,s,iv,d,'synthetic')

# Rational proof ingredients for log(3)>=1 and tangent debit.
assert F(8,7)**8<=3
L=F(2591,12500);a=F(943,1350);M=F(41209,390625)
for fi in range(201):
    f=F(fi,100)
    for ci in range(26):
        c=F(ci,100);y=f/4+c
        if not y:continue
        if f<=1:assert 3*y-2<=y-1-F(1,2)*(1-f)
        else:assert max(0,1-f)==0
        counts['scalar_checks']+=1
for U in (F(997,1350),F(897,1000)):
    for i in range(1001):
        tau=F(1,2)+(U-F(1,2))*F(i,1000)
        assert (U-tau)*(1-F(9,25)*(U+tau-2*a))>=0
        assert tau-F(4,5)*(L+F(9,20)*(tau-a)**2)<=U-F(4,5)*(L+F(9,20)*(U-a)**2)
        counts['tangent_checks']+=1
    b=1-U+F(4,5)*L+F(9,25)*(U-a)**2
    if U==F(997,1350):
        assert b>=F(427,1000) and a-F(1,25)-F(4,3)*F(26,125)>=F(381,1000)
        assert L+F(9,20)*F(1,25)**2==F(26,125)
    else:
        assert b>=F(283,1000) and F(1,2)-F(4,3)*F(9,40)==F(1,5)
        assert L+F(9,20)*(U-a)**2>=F(9,40)
    counts['endpoint_checks']+=3
counts['passed']=True
print(json.dumps(counts,sort_keys=True,indent=2))
