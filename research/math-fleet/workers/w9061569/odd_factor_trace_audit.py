"""Exact tests for the odd-degree trace penalty and cubic trace window.
No floating-point eigenvalues. The synthetic matrices are not adjacency graphs.
"""
import json, math
from fractions import Fraction as F
from functools import lru_cache
import sympy as sp
import networkx as nx
import numpy as np
x=sp.Symbol('x')

@lru_cache(None)
def factor_info(p):
    data=[]
    for f,k in sp.factor_list(p)[1]:
        if f.degree()%2==0: continue
        ii=f.intervals()
        assert sum(mult for _,mult in ii)==f.degree()
        if f.degree()==3 and not all(a>=0 or b<=0 for (a,b),_ in ii):
            ii=f.intervals(eps=sp.Rational(1,100))
        mixed=any(b<=0 for (a,b),_ in ii) and any(a>=0 for (a,b),_ in ii)
        # Irreducible cubic cannot have a zero root; isolate across zero if needed.
        if f.degree()==3:
            assert all(a>=0 or b<=0 for (a,b),_ in ii)
        c=list(map(int,f.all_coeffs())); r=f.degree(); pows=[r]
        for j in range(1,5):
            pows.append(-sum(c[i]*pows[j-i] for i in range(1,min(j-1,r)+1))-(j*c[j] if j<=r else 0))
        data.append((r,k,mixed,pows))
    return data

def check(poly,m,out,kind):
    d=m*m
    for r,k,mixed,p in factor_info(poly):
        # V= sum (lambda^2+lambda-m^2)^2, D=sum lambda^2 - V.
        V=p[4]+2*p[3]+(1-2*d)*p[2]-2*d*p[1]+r*d*d
        assert V>=0
        assert 16*r*V>=max(0,4*m-r-1)**2
        out[kind+'_odd_checks']+=k
        if r!=3: continue
        assert 3*V>=(m-1)**2
        out[kind+'_cubic_checks']+=k
        D=p[2]-V
        if mixed:
            out[kind+'_mixed_cubic_checks']+=k
            if D>0: out[kind+'_positive_mixed_cubic']+=k
            if m>=20:
                a=p[1]
                inner=a in {m-2,m-1,-m-2,-m-1}
                outer=a in {m-3,m,-m-3,-m}
                if D>0: assert inner or outer
                if not inner: assert D<=21*m
                out[kind+'_large_mixed_window_checks']+=k
                if D>21*m:
                    assert inner
                    out[kind+'_strict_inner_controls']+=k
                if outer and D>0: out[kind+'_positive_outer_controls']+=k

def c4free(G):
    for v in G:
        seen=set()
        for u in G[v]:
            for w in G[u]:
                if w==v: continue
                if w in seen: return False
                seen.add(w)
    return True

def matrixpoly(M): return sp.Poly(M.charpoly(x).as_expr(),x)
def reflection(p): return sp.Poly((-1)**p.degree()*p.as_expr().subs(x,-x-1),x)

def main():
    out={k+'_'+s:0 for k in ('graph','synthetic') for s in ('odd_checks','cubic_checks','mixed_cubic_checks','positive_mixed_cubic','large_mixed_window_checks','strict_inner_controls','positive_outer_controls')}
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and nx.is_connected(G) and c4free(G)]
    graphs += [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.path_graph(12),nx.cycle_graph(14)]
    out['graphs']=len(graphs); out['irregular_graphs']=sum(len(set(dict(G.degree()).values()))>1 for G in graphs)
    for G in graphs:
        assert c4free(G)
        p=matrixpoly(sp.Matrix(nx.to_numpy_array(G,dtype=np.int64)))
        for q in (p,reflection(p)):
            for m in (1,2,3,20): check(q,m,out,'graph')
    # Symmetric integral three-by-three matrices: the off-diagonal m creates
    # roots near +/- m and the third diagonal is near +/- m. These are not graphs.
    for m in (20,21,25,50,100,200):
        for a in (-3,-2,-1,0,1,2):
            for b in (-2,-1,0,1):
                for c in (-2,-1,0,1):
                    M=sp.Matrix([[a,m,1],[m,b,-1],[1,-1,m+c]])
                    p=matrixpoly(M)
                    for q in (p,reflection(p)): check(q,m,out,'synthetic')
    # Scalar exact real controls (rational roots) for all odd lengths, no irreducibility needed.
    from itertools import product
    count=0
    for m in (1,2,3,10,20,100):
        for a,b,c in product(range(-3,4),repeat=3):
            roots=[F(m)+F(a,3),-F(m)+F(b,3),F(m)+F(c,3)]
            if sum(roots).denominator!=1: continue
            V=sum((v*v+v-m*m)**2 for v in roots)
            assert 3*V>=(m-1)**2
            count+=1
    out['rational_cubic_controls']=count
    # Sharpness family: m=9*s^2. The two positive roots straddle m-1/3
    # within 1/(3*s), while the third lies within 2/(3*s) of -m-1/3.
    # These intervals exclude all integers, proving cubic irreducibility.
    out['sharp_family_checks']=0
    for s in range(3,104):
        m=9*s*s
        p=sp.Poly(x**3+(1-m)*x*x+(-m*m-2*m//3)*x+
                  (m**3-m*m//3+2*m//9-1),x)
        a=sp.Rational(m)-sp.Rational(1,3); t=sp.Rational(1,3*s)
        assert p.eval(a)<0 and p.eval(a-t)>0 and p.eval(a+t)>0
        assert 2*t<sp.Rational(1,3)
        assert p.is_irreducible
        data=factor_info(p); assert len(data)==1
        r,k,mixed,pow=data[0]; assert r==3 and k==1 and mixed
        d=m*m
        V=pow[4]+2*pow[3]+(1-2*d)*pow[2]-2*d*pow[1]+3*d*d
        assert F(V)==F(m*m,3)+F(32*m,9)+2
        assert F(pow[2]-V)==F(8*m*m,3)-F(38*m,9)-1
        out['sharp_family_checks']+=1
    out['passed']=True
    assert out['graph_cubic_checks']>0 and out['synthetic_strict_inner_controls']>0
    print(json.dumps(out,sort_keys=True,indent=2))

if __name__=='__main__': main()
