"""Rational half-angle projection for binary words on a twelve-edge unit path."""
from functools import lru_cache
from collections import Counter
from math import comb
import sympy as sp
from sympy.polys.rings import ring
from thirteen_path_model import words,model
x,y=sp.symbols('x y');R,X,Y=ring('x,y',sp.ZZ)

@lru_cache(None)
def coeff(var,j):
    X=(R.gens[var])
    return (sum(((-1)**(k//2)*comb(2*j,k)*X**k for k in range(0,2*j+1,2)),R.zero),
            sum(((-1)**(k//2)*comb(2*j,k)*X**k for k in range(1,2*j+1,2)),R.zero))
@lru_cache(None)
def trigpoly(poly):
    A=max(k[0] for k,v in poly);B=max(k[1] for k,v in poly)
    z=R.zero
    for (a,b),c in poly:
        u,v=coeff(0,a);s,t=coeff(1,b)
        z+=c*(u*s-v*t)*(1+X**2)**(A-a)*(1+Y**2)**(B-b)
    return sp.Poly.from_dict(z.to_dict(),(x,y),domain=sp.ZZ)
@lru_cache(None)
def factors(poly):
    P=trigpoly(poly)
    assert not P.is_zero
    active=[]
    for f,k in P.factor_list()[1]:
        e=f.as_expr()
        if not e.free_symbols:continue
        if len(e.free_symbols)==1:
            v=next(iter(e.free_symbols));g=sp.Poly(e,v,domain=sp.QQ)
            forbidden=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
            g=g.exquo(g.gcd(forbidden))
            if not g.count_roots(0,sp.Rational(3,20) if v==x else sp.Rational(3,5)):continue
        if e in [x-y,y-x]:continue
        if all(c>0 for c in f.coeffs()) or all(c<0 for c in f.coeffs()):continue
        active.append(e)
    return tuple(active)
@lru_cache(None)
def resultant(f,g,drop):
    keep=y if drop==x else x
    return sp.Poly(sp.resultant(f,g,drop),keep,domain=sp.QQ)
def possible(g,v):
    if g.is_zero:return True
    g=g.sqf_part();P=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
    g=g.exquo(g.gcd(P))
    return g.count_roots(0,sp.Rational(3,20) if v==x else sp.Rational(3,5))>0

def test(eqs):
    # Collect simplest conditions lazily for the expensive bivariate projections.
    rows=[]
    for eq in eqs:
        r=set(f for p in eq for f in factors(p))
        if not r:return []
        rows.append(r)
    rows.sort(key=lambda row:(len(row),sum(sp.count_ops(f) for f in row)))
    left=[]
    for f in sorted(rows[0],key=str):
        d=y if y in f.free_symbols else x
        k=x if d==y else y
        g=sp.Poly(0,k,domain=sp.QQ)
        for row in rows[1:]:
            if f in row:continue
            s=sp.Poly(1,k,domain=sp.QQ)
            for h in row:s*=resultant(f,h,d)
            g=g.gcd(s)
            if not possible(g,k):break
        if possible(g,k):left.append((f,g.as_expr()))
    return left
def run():
    c=Counter()
    for i,(b,_,_,_) in enumerate(words()):
        if len(set(b))!=3 or b>tuple(b[(3-i)%13] for i in range(13)):continue
        data=model(b)
        if not data:continue
        _,eqs,polys=data
        left=test(eqs)
        for f,projection in left:
            assert b==tuple(map(int,'2112101121101')) and f==3*x*x*y-2*x+y
            possible_factors=[sp.Poly(g,x,domain=sp.QQ) for g,_ in sp.factor_list(projection)[1] if possible(sp.Poly(g,x,domain=sp.QQ),x)]
            assert len(possible_factors)==1
            quartic=possible_factors[0]
            assert quartic.monic()==sp.Poly(9*x**4-54*x*x+1,x,domain=sp.QQ).monic()
            chord=tuple(sorted(polys[5,2].items()))
            numerator=trigpoly(chord).as_expr().subs(y,2*x/(1+3*x*x))
            top=sp.cancel(numerator).as_numer_denom()[0]
            assert sp.Poly(top,x,domain=sp.QQ).rem(quartic).is_zero
            c['coincidence']+=1
        c['words']+=1
        print(i,''.join(map(str,b)),'projected branches',len(left),flush=True)
    print(dict(c),flush=True)
    assert c=={'words':42,'coincidence':1}
if __name__=='__main__':run()
