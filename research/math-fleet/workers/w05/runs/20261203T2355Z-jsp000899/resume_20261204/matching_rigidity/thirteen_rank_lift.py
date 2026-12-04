"""Outward rational interval checks over finite real-resultant fibers."""
from functools import lru_cache
from collections import Counter
import sympy as sp
from thirteen_multi_algebra import x,y,possible,trigpoly
D=2**90

def ceil(a,b):return -((-a)//b)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,b):
    v=[s*t for s in a for t in b]
    return min(v)//D,ceil(max(v),D)
def scalar(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def quotient(a,b):
    assert b[0]>0
    return min(i*D//j for i in a for j in b),max(ceil(i*D,j) for i in a for j in b)
@lru_cache(None)
def form(p):
    return tuple((i,j,int(c)) for (i,j),c in p.terms())
def reduce_edge(f,p):
    f=sp.Poly(f,y)
    for d in [y-x,y+x,y,3*y*y-1]:
        while True:
            a,b=sp.div(f,sp.Poly(d,y),domain=sp.QQ.frac_field(x))
            if not all(sp.Poly(c,x,domain=sp.QQ).rem(p).is_zero for c in b.all_coeffs()):break
            f=sp.Poly(a.as_expr(),y)
    return sp.Poly(f.as_expr(),x,y,domain=sp.QQ).clear_denoms(convert=True)[1]
def prove(res,raw,ranks,limit=42):
    cached={}
    for t,v in raw.items():
        poly=tuple(sorted(v.items()))
        lim=tuple(max(abs(k[i]) for k,c in poly) for i in range(2))
        cached[t]=form(trigpoly(poly)),lim
    stats=Counter();bad=[]
    for f,G in res:
      assert not G.is_zero and G.gens==(x,)
      for p,k in G.factor_list()[1]:
        if not possible(p,x):continue
        q=reduce_edge(f,p)
        F=form(q)
        for (L,R),m in p.intervals(eps=sp.QQ(1,2**62)):
            if R<=0 or L>=sp.QQ(1,5):continue
            X=(int(sp.floor(L*D)),int(sp.ceiling(R*D)))
            stats['root intervals']+=1
            def visit(Y,depth):
                stats['boxes']+=1
                if Y[1]<=X[0]:return
                @lru_cache(None)
                def power(i,k):
                    if not k:return D,D
                    return times(X if i==0 else Y,power(i,k-1))
                @lru_cache(None)
                def mon(k,l):return times(power(0,k),power(1,l))
                @lru_cache(None)
                def evalpoly(P):
                    r=(0,0)
                    for k,l,c in P:r=plus(r,scalar(mon(k,l),c))
                    return r
                a=evalpoly(F)
                if a[0]>0 or a[1]<0:return
                @lru_cache(None)
                def den(i,k):
                    if not k:return D,D
                    return times(plus((D,D),power(i,2)),den(i,k-1))
                values={}
                for t,(P,(j,k)) in cached.items():
                    v=quotient(evalpoly(P),times(den(0,j),den(1,k)));values[t]=v
                    if v[0]>D or v[1]<=0:return
                intervals=sorted(set(values.values()),key=lambda s:s[1])
                last=0;owned=0
                for a,b in intervals:
                    if a>last:owned+=1;last=b
                if owned>=9:return
                fixed={}
                for t,(a,b) in values.items():
                    l,h=ranks[t]
                    if l!=h:continue
                    if l in fixed:a=max(a,fixed[l][0]);b=min(b,fixed[l][1])
                    if a>b:return
                    fixed[l]=(a,b)
                for t,(a,b) in values.items():
                    lo,hi=ranks[t]
                    if all(i in fixed and (a>fixed[i][1] or b<fixed[i][0]) for i in range(lo,hi+1)):return
                if depth==limit:
                    bad.append((p.degree(),X,Y,owned));return
                mi=sum(Y)//2
                visit((Y[0],mi),depth+1);visit((mi,Y[1]),depth+1)
            visit((max(0,X[0]),ceil(3*D,5)),0)
    return dict(stats),bad
