"""Exact rational interval audit for the two-integer norm and mixed-factor budget.
Graph controls are genuine C4-free graphs. Synthetic polynomials are not graph spectra.
Requires networkx and sympy; no numerical eigensolver or floating point arithmetic.
"""
from fractions import Fraction as F
from math import isqrt
import json
import networkx as nx
import sympy as sp

X = sp.Symbol('x')
COUNTS = dict(graphs=0, irregular=0, same_sign_graphs=0, graph_same_sign_factors=0,
              graph_mixed_factors=0, graph_budget_checks=0, graph_low_debit_checks=0,
              principal_correction_checks=0, synthetic_polynomials=0, synthetic_budget_checks=0,
              synthetic_low_debit_checks=0, norm_evaluations=0, weighted_squares=0,
              scale_arithmetic=0, sqrt_debit_arithmetic=0, near_joint_cost=0,
              narrow_constants=0, wide_constants=0)
THRESHOLDS = [(F(21609,250000), F(21,40)), (F(47089,250000), F(11,20))]

def frac(x):
    return F(int(x.p),int(x.q)) if hasattr(x,'p') else F(x)

def sqrt_bounds(d):
    den=10**10
    root=isqrt(d*den*den)
    return F(root,den), F(root if root*root==d*den*den else root+1,den)

def c4free(g):
    ns={v:set(g[v]) for v in g}
    return all(len(ns[u]&ns[v])<=1 for u in g for v in g if u<v)

def cycle_avoiding(n, forbidden):
    # Deterministic backtracking, starting from 0, in the dense complement.
    def rec(path, rem):
        if not rem:
            return path if tuple(sorted((path[-1],0))) not in forbidden else None
        for v in sorted(rem):
            if tuple(sorted((path[-1],v))) not in forbidden:
                result=rec(path+[v],rem-{v})
                if result is not None:return result
        return None
    path=rec([0],set(range(1,n)))
    assert path is not None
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
    p=nx.petersen_graph()
    c=cycle_avoiding(10,set(tuple(sorted(e)) for e in p.edges()))
    g=stack_layers([p,c]);yield g
    yield nx.disjoint_union(g,nx.star_graph(16))
    cover=nx.Graph();cover.add_nodes_from(range(2*len(g)))
    for u,v in g.edges():cover.add_edges_from([(u,v+len(g)),(v,u+len(g))])
    assert c4free(cover);yield cover
    h=nx.heawood_graph();c2=cycle_avoiding(14,set(tuple(sorted(e)) for e in h.edges()))
    c1=cycle_avoiding(14,set(tuple(sorted(e)) for e in c2.edges()))
    g3=stack_layers([c1,c2,h]);yield g3
    yield nx.disjoint_union(g3,nx.star_graph(36))

def factor_roots(poly):
    # Each returned interval belongs to exactly one irreducible factor.
    items=[]
    factors=[]
    for f,k in sp.factor_list(poly)[1]:
        f=sp.Poly(f,X);assert f.LC()==1
        intervals=f.intervals(eps=sp.Rational(1,10**9))
        assert sum(mul for _,mul in intervals)==f.degree()
        sign=1 if all(a>0 for (a,b),_ in intervals) else -1 if all(b<0 for (a,b),_ in intervals) else 0
        nonlinear=f.degree()>=2
        facid=len(factors);factors.append((f,k,sign,nonlinear))
        for (a,b),mul in intervals:
            assert mul==1
            items.extend((frac(a),frac(b),facid,sign if nonlinear else 0) for _ in range(k))
    return factors,items

def eval_factor_budget(factors,items,d,kind):
    h0,h1=sqrt_bounds(d);m=isqrt(d);r0=h0-m;r1=h1-m
    cmax=F(1,4) if r0<=F(1,2)<=r1 else max(r0*(1-r0),r1*(1-r1))
    assert 0<=cmax<=F(1,4)
    principal=max(range(len(items)),key=lambda k:items[k][:2])
    # Include every one-sign nonlinear factor, even the factor of the omitted principal.
    selected=[];principal_error=0
    for f,k,sign,nonlinear in factors:
        if nonlinear and sign:
            if kind=='graph':COUNTS['graph_same_sign_factors']+=1
            for a in (m,m+1):
                norm=abs(int(f.eval(sign*a)))
                assert norm>=1;COUNTS['norm_evaluations']+=1
        elif nonlinear and kind=='graph':COUNTS['graph_mixed_factors']+=1
    for idx,(a,b,facid,sign) in enumerate(items):
        if not sign:continue
        lo,hi=(a,b) if sign==1 else (-b,-a)
        assert 0<lo<=hi
        delta=max(abs(lo-h1),abs(hi-h0))
        fupper=max(abs(d-lo*lo),abs(d-hi*hi))**2/d
        if idx==principal:
            # log(q) <= k if q<=2^k; log(2)<=1.
            qmax=delta*delta+cmax
            while qmax>2**principal_error:principal_error+=1
            COUNTS['principal_correction_checks']+=1
        else:selected.append((delta,fupper))
    if not selected:return False
    n=len(selected);E=sum((max(F(0),f-1) for _,f in selected),F(0))
    err=8*sum((delta for delta,_ in selected),F(0))/h0+4*principal_error
    for theta,u in THRESHOLDS:
        assert (1+theta)/4<=u*u and 0<=u<=1
        low=sum(f<=theta for _,f in selected)
        lhs=(3-4*cmax)*n+(1-theta+4*(1-u)**2)*low
        assert lhs<=E+err,(kind,d,n,low,lhs,E,err)
        COUNTS[kind+'_budget_checks']+=1
        COUNTS[kind+'_low_debit_checks']+=bool(low)
    return True

for g in controls():
    assert c4free(g);COUNTS['graphs']+=1
    deg=[d for _,d in g.degree()];COUNTS['irregular']+=len(set(deg))>1
    poly=sp.Matrix(nx.to_numpy_array(g,nodelist=sorted(g),dtype=int)).charpoly(X).as_poly()
    factors,items=factor_roots(poly)
    COUNTS['same_sign_graphs']+=any(s and nl for _,_,s,nl in factors)
    for d in sorted({min(deg),max(deg),max(1,min(deg)-1)}):
        if d>0:eval_factor_budget(factors,items,d,'graph')

# Synthetic irreducible same-sign quadratics/cubics with nonzero low-band mass,
# including omitted irrational principal roots and nonsquare degree references.
for h in [10,100,1000,10000]:
    for off in [0,1,h//3,h]:
        d=h*h+off
        for k in [2,3,5,8,13]:
            f=(X-h)**2-k*(X-h)-1
            for q in [f, f.subs(X,-X), (X-h)**3-(X-h)**2-2*(X-h)+1]:
                q=sp.Poly(q,X).monic()
                poly=sp.Poly(q.as_expr()*(X-d),X)
                facts,items=factor_roots(poly)
                eval_factor_budget(facts,items,d,'synthetic');COUNTS['synthetic_polynomials']+=1
        q=sp.Poly((X-d)*(X-h)-1,X)
        facts,items=factor_roots(q)
        eval_factor_budget(facts,items,d,'synthetic');COUNTS['synthetic_polynomials']+=1

for i in range(101):
    r=F(i,100)
    for k in range(-15,16):
        x=F(k,7)
        assert (1-r)*x*x+r*(x-1)**2==(x-r)**2+r*(1-r)
        COUNTS['weighted_squares']+=1
    for j in range(1,51):
        a=F(1,2)+F(j,100)
        assert 1/a-1<=2*(1-a)
        c=r*(1-r);w=F(j,17)
        assert a*a*(w+c)<=a*a*w+c
        COUNTS['scale_arithmetic']+=1
    for theta,u in THRESHOLDS:
        for j in range(101):
            root=u*F(j,100)
            assert (1-root)**2>=(1-u)**2
            assert 2*root-2<=root*root-1-(1-u)**2
            COUNTS['sqrt_debit_arithmetic']+=1
    for a in [F(147,1000),F(217,1000)]:
        r0=a*r
        assert 3-4*r0*(1-r0)>=4*(1-a)**2-1
        COUNTS['near_joint_cost']+=1

for a,h,u,E,e,lo,hi,z,bound,kind in [
    (F(147,1000),F(9,100),F(21,40),F(26,125),F(1125,164836),F(9,20),F(6659,12500),F(9,250),F(1,3),'narrow'),
    (F(217,1000),F(19,100),F(11,20),F(21,100),F(2125,82418),F(41,100),F(3567,6250),F(0),F(233,1000),'wide')]:
    theta=4*a*a;C=4*(1-a)**2-1;D=3-theta+4*(1-u)**2
    assert theta<h and (1+theta)/4<=u*u
    assert lo-e/(1-h)-E/C>bound
    assert 1-hi-e/theta-E/D>bound
    COUNTS[kind+'_constants']+=4
    if kind=='narrow':
        assert (lo-z)/2-e/(1-h)-E/C>F(82,1000)
        assert (1-hi-z)/2-e/theta-E/D>F(82,1000)
        COUNTS[kind+'_constants']+=2
COUNTS['passed']=True
print(json.dumps(COUNTS,sort_keys=True,indent=2))
