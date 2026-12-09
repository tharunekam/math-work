"""Exact one-variable carrier projection for the symmetric pentagonal diameter 7-cycle.

Residual polynomial factors are irreducible over Q. Every complete physical
configuration with eight old hues specializes each of its exterior sites to
one of the non-diameter spoke words checked below.
"""
import argparse,json
from collections import defaultdict
from itertools import combinations,product
from flint import fmpz_mpoly_ctx,fmpz_poly

R=fmpz_mpoly_ctx.get(('w','z','t'))
w,z,t=R.gens()
zero=R.constant(0)
phi=z**4+z**3+z*z+z+1
cyc=lambda f:f%phi
u,U,v,V=z*z,z**3,z**4,z
L=cyc(2-u-U)
A=cyc(t*u+t*t)
B=cyc(t*U+L)
trace=cyc(A+B)
constant=cyc(A*B-L*t*t)
frame=w*w-trace*w+constant
def red(f):
    return cyc(cyc(f)%frame)
def dist(s,q):
    return red((s[0]-q[0])*(s[1]-q[1]))
points=[(t*u,t*U),(w,w),(t*U,t*u),(t*v,t*V),(A,B),(B,A),(t*V,t*v)]
points=[(red(a),red(b)) for a,b in points]
colors=[]
for i,j in combinations(range(7),2):
    h=dist(points[i],points[j])
    if h not in colors:colors.append(h)
diameter=red(L*t*t)
old=[h for h in colors if h!=diameter]
assert len(colors)==8 and len(old)==7
def conjugate(h,k):
    return cyc(R.from_dict({(a,b*k,c):v for (a,b,c),v in h.to_dict().items()}))
def norm(f):
    f=red(f)
    terms=f.to_dict()
    a=R.from_dict({(0,j,k):v for (i,j,k),v in terms.items() if i==0})
    b=R.from_dict({(0,j,k):v for (i,j,k),v in terms.items() if i==1})
    assert f==a+b*w
    n=cyc(a*a+trace*a*b+constant*b*b)
    if not n:return fmpz_poly()
    g=R.constant(1)
    for k in (1,2,3,4):
        g=cyc(g*conjugate(n,k))
    d=g.to_dict()
    assert all(not i and not j for i,j,k in d)
    lo=min(k for i,j,k in d);hi=max(k for i,j,k in d)
    q=fmpz_poly([int(d.get((0,0,k),0)) for k in range(lo,hi+1)])
    return q//q.content()
def factors(f):
    p=norm(f)
    if not p:return None
    return {tuple(int(s) for s in g.coeffs()) for g,e in p.factor()[1]}
def ledger():
    i,j,k=0,2,3
    (a,b),(c,d),(g,h)=(points[s] for s in (i,j,k))
    p,q,r,s=red(d-b),red(c-a),red(h-b),red(g-a)
    det=red(p*s-q*r);out={}
    P=[(red(det*u),red(det*v)) for u,v in points]
    hh=[red(det*det*u) for u in old]
    for x,y,z0 in product(range(7),repeat=3):
        f=red(c*d-a*b+old[x]-old[y])
        g0=red(g*h-a*b+old[x]-old[z0])
        T=(red(s*f-q*g0),red(p*g0-r*f))
        if T in P:continue
        eq=red(dist(T,P[i])-hh[x])
        others=[[red(dist(T,P[m])-u) for u in hh] for m in range(7) if m not in (i,j,k)]
        ft=factors(eq)
        if ft is None:
            for tests in others:
                fs=[factors(b) for b in tests]
                if all(x is not None for x in fs):
                    ft=set.union(*fs);break
        out[x,y,z0]=[ft,others]
    return out
def solve():
    rows=ledger()
    universals=[w for w,(fs,_) in rows.items() if fs is None]
    union=set().union(*(fs for fs,tests in rows.values() if fs is not None))
    initial={f:[w for w,(fs,_) in rows.items() if fs is None or f in fs] for f in union}
    work={f:w for f,w in initial.items() if len(w)>=10}
    testscores={}
    for f,words in work.items():
        F=fmpz_poly(list(f));kept=[]
        for word in words:
            if word not in testscores:testscores[word]=[[norm(q) for q in g] for g in rows[word][1]]
            if all(any(not u or not u%F for u in g) for g in testscores[word]):kept.append(word)
        work[f]=kept
    bad=set()
    for z0 in colors+[red(a-b) for a,b in combinations(colors,2)]:
        fs=factors(z0);assert fs is not None
        bad.update(fs)
    return dict(scope='eight distinct endpoint lengths; projected exterior-site incidence over Q',
        words=len(rows),universal=universals,initial_factor_count=len(initial),
        initial_population_ten=len(work),after_observer_checks=[dict(t=list(f),words=ws)
            for f,ws in sorted(work.items()) if len(ws)>=10],
        palette_exceptions=[list(f) for f in sorted(bad)],
        largest_other_population=max((len(w) for w in work.values() if len(w)<10),default=0))
if __name__=='__main__':
    print(json.dumps(solve(),separators=(',',':')))
