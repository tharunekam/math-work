"""Exact abscissa projection and three-angle rational interval verification."""
from functools import lru_cache
from math import isqrt
from collections import Counter
from thirteen_multi_algebra import *
from thirteen_rank_lift import D,ceil,plus,times,scalar,quotient

def projection(eqs):
    B=trigpoly(eqs[0][0]).as_expr()
    expected=16*y**2*(1-y**2)**2-4*z**2*(1-y**2+11*y**4-3*y**6)
    assert len(eqs[0])==1 and sp.expand(B-expected)==0
    rs=[]
    for row in eqs[1:]:
        R=set()
        for poly in row:
            p=sp.Poly(sp.resultant(B,trigpoly(poly).as_expr(),z),x,y,domain=sp.QQ)
            for q,k in p.factor_list()[1]:
                if all(v>0 for v in q.coeffs()) or all(v<0 for v in q.coeffs()):continue
                v=q.as_expr()
                if v in (x-y,y-x):continue
                if len(v.free_symbols)==1:
                    t=next(iter(v.free_symbols))
                    if not possible(sp.Poly(v,t,domain=sp.QQ),t):continue
                R.add(v)
        rs.append(R)
    out=set()
    for f in rs[0]:
        g=sp.Poly(0,x,domain=sp.QQ)
        for row in rs[1:]:
            h=sp.Poly(1,x,domain=sp.QQ)
            for q in row:h*=sp.Poly(sp.resultant(f,q,y),x,domain=sp.QQ)
            g=g.gcd(h)
        assert not g.is_zero
        out.update(q.monic() for q,k in g.factor_list()[1] if possible(q,x))
    return out

def boxes(raw,r,roots):
    cache={}
    for t,g in raw.items():
        g=tuple(sorted(g.items()))
        lim=tuple(max(abs(k[i]) for k,c in g) for i in range(3))
        terms=tuple((k,int(c)) for k,c in trigpoly(g).terms())
        cache[t]=terms,lim
    stats=Counter();bad=[]
    for p in roots:
        for (lo,hi),m in p.intervals(eps=sp.QQ(1,2**65)):
            if hi<=0 or lo>=sp.QQ(1,5):continue
            X=int(sp.floor(lo*D)),int(sp.ceiling(hi*D))
            stats['x roots']+=1
            def visit(Y,depth):
                stats['boxes']+=1
                unit=D,D
                yy=times(Y,Y);yy2=times(yy,yy);yy3=times(yy2,yy)
                onesub=plus(unit,scalar(yy,-1))
                den=plus(plus(onesub,scalar(yy2,11)),scalar(yy3,-3))
                assert den[0]>0
                Z2=quotient(times(scalar(yy,4),times(onesub,onesub)),den)
                h=isqrt(Z2[1]*D)
                Z=isqrt(Z2[0]*D),h+(h*h!=Z2[1]*D)
                if Z[1]<=Y[0] or Z[0]>=ceil(3*D,5):return
                R=(X,Y,Z)
                @lru_cache(None)
                def power(i,j):
                    return times(R[i],power(i,j-1)) if j else unit
                @lru_cache(None)
                def mon(k):
                    u=unit
                    for i,j in enumerate(k):u=times(u,power(i,j))
                    return u
                @lru_cache(None)
                def denom(i,k):
                    return times(plus(unit,power(i,2)),denom(i,k-1)) if k else unit
                @lru_cache(None)
                def value(terms,s):
                    v=(0,0);z=unit
                    for k,c in terms:v=plus(v,scalar(mon(k),c))
                    for i,k in enumerate(s):z=times(z,denom(i,k))
                    return quotient(v,z)
                V={t:value(*g) for t,g in cache.items()}
                if any(a>D or b<=0 for a,b in V.values()):return
                fixed={}
                for t,(a,b) in V.items():
                    lo,hi=r[t]
                    if lo!=hi:continue
                    if lo in fixed:a=max(a,fixed[lo][0]);b=min(b,fixed[lo][1])
                    if a>b:return
                    fixed[lo]=(a,b)
                for t,(a,b) in V.items():
                    lo,hi=r[t]
                    if all(i in fixed and (a>fixed[i][1] or b<fixed[i][0]) for i in range(lo,hi+1)):return
                if depth>=45:
                    bad.append((X,Y,Z));return
                mi=sum(Y)//2
                visit((Y[0],mi),depth+1);visit((mi,Y[1]),depth+1)
            visit((max(0,X[0]),ceil(3*D,5)),0)
    return stats,bad
