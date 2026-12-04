from collections import Counter
from functools import lru_cache
from pathlib import Path
from itertools import combinations
import sympy as sp
from thirteen_tree_projection import trigpoly,model,V
from thirteen_multi_geometry import graph,angular_coordinates,chord
x,y,z=V

def rows(filename="thirteen_large_pair_ranks.txt"):
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        a,b,c,d=line.split()
        if a=='shape':
            J=tuple(map(int,b.strip(',').split(',')));K=tuple(i for i in range(13) if int(d)>>i&1)
            edges,ns,good,A,F,G,R=graph(J,K);visit=set();comps=[]
            for u in range(13):
                if u in visit:continue
                C=[u];visit.add(u)
                for v in C:
                    for w in ns[v]:
                        if w in visit:continue
                        visit.add(w);C.append(w)
                comps.append(C)
            size=tuple(sorted(map(len,comps)))
        else:
            b=tuple(map(int,b));r={(i,t):(int(d[2*(6*i+t-1)]),int(d[2*(6*i+t-1)+1])) for i in range(13) for t in range(1,7)}
            yield J,K,b,r,size

@lru_cache(None)
def possible(p,v):
    if p.is_zero:return True
    if p.degree()==0:return False
    p=p.sqf_part()
    f=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
    p=p.exquo(p.gcd(f))
    return p.count_roots(0,sp.Rational(1,5) if v==x else sp.Rational(3,5))>0

@lru_cache(None)
def factors(p):
    raw=trigpoly(p);out=[]
    for q,_ in raw.factor_list()[1]:
        e=q.as_expr()
        if e in (x-y,y-x):continue
        if all(c>0 for c in q.coeffs()) or all(c<0 for c in q.coeffs()):continue
        if len(e.free_symbols)==1:
            v=next(iter(e.free_symbols))
            if not possible(sp.Poly(e,v,domain=sp.QQ),v):continue
        out.append(e)
    return tuple(out)
@lru_cache(None)
def resultant(f,g,drop):
    v=y if drop==x else x
    return sp.Poly(sp.resultant(f,g,drop),v,domain=sp.QQ)
def test(eqs):
    if not eqs:return None
    rs=[]
    for row in eqs:
        a={f for p in row for f in factors(p)}
        if not a:return []
        rs.append(a)
    rs.sort(key=lambda r:(len(r),sum(sp.count_ops(e) for e in r)))
    out=[]
    for f in sorted(rs[0],key=str):
        d=y if y in f.free_symbols else x;v=x if d==y else y
        p=sp.Poly(0,v,domain=sp.QQ)
        for row in rs[1:]:
            if f in row:continue
            s=sp.Poly(1,v,domain=sp.QQ)
            for g in row:s*=resultant(f,g,d)
            p=p.gcd(s)
            if not possible(p,v):break
        if possible(p,v):out.append((f,p))
    return out
def unary(eqs):
    p=sp.Poly(0,x,domain=sp.QQ)
    for row in eqs:
        s=sp.Poly(1,x,domain=sp.QQ)
        for f in row:s*=trigpoly(f)
        p=p.gcd(s)
        if not possible(p,x):return []
    return [p]
