"""Independent norm projection and interval check for the two ternary fibers."""

from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys
import sympy as sp
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'matching_rigidity'))
from thirteen_multi_algebra import angular_coordinates,rows,model,x,y,z,trigpoly
from verify_four_nine_fibers import D,add,ceil,cmul,mul,scale,unit

upper=sp.Rational(3,5)


def interval_factor(p,var):
    hi=sp.Rational(1,5) if var==x else upper
    return any(a<hi and b>0 for (a,b),_ in p.intervals(eps=sp.Rational(1,2**72))
               if not (a==b==0))


def projection(eqs):
    c0=4*y*y*(1-y*y)**2
    c2=1-y*y+11*y**4-3*y**6
    B=c2*z*z-c0
    assert sp.expand(trigpoly(eqs[0][0]).as_expr()+4*B)==0
    unions=[]
    for row in eqs[1:]:
        factors=set()
        for f in row:
            # Reduce to a+b*z using the positive equation z²=c0/c2.
            # The pseudoremainder has only a power of c2 as a multiplier.
            h=sp.Poly(sp.prem(trigpoly(f).as_expr(),B,z),z)
            assert h.degree()<=1
            a,b=h.nth(0),h.nth(1)
            norm=sp.Poly(c2*a*a-c0*b*b,x,y)
            assert not norm.is_zero
            for p,_ in norm.factor_list()[1]:
                e=p.as_expr()
                if e in (y-x,x-y) or e==c2: continue
                if all(v>0 for v in p.coeffs()) or all(v<0 for v in p.coeffs()):continue
                if len(e.free_symbols)==1:
                    t=next(iter(e.free_symbols))
                    if e in (3*t*t-1,1-3*t*t):continue
                    if not interval_factor(sp.Poly(e,t),t):continue
                factors.add(e)
        assert factors
        unions.append(factors)
    roots=set()
    for f in unions[0]:
        G=sp.Poly(0,x)
        for others in unions[1:]:
            if f in others:continue
            R=sp.Poly(1,x)
            for g in others:R*=sp.Poly(sp.resultant(f,g,y),x)
            G=G.gcd(R)
        assert not G.is_zero
        roots.update(p.monic() for p,_ in G.factor_list()[1] if interval_factor(p,x))
    assert len(roots)==1
    abscissa=roots.pop()
    assert abscissa.degree()==36
    return [(int(sp.floor(a*D)),int(sp.ceiling(b*D)))
            for (a,b),_ in abscissa.intervals(eps=sp.Rational(1,2**75))
            if a<sp.Rational(1,5) and b>0]


def lift(raw,rank,X):
    visits=0
    pending=[(max(X[0],0),ceil(7*D,12),0)]
    while pending:
        l,h,depth=pending.pop();visits+=1
        if h<=X[0]:continue
        Y=l,h;one=D,D
        q=mul(Y,Y);ome=add(one,scale(q,-1))
        numerator=scale(mul(q,mul(ome,ome)),4)
        den=add(ome,mul(mul(q,q),add((11*D,11*D),scale(q,-3))))
        assert den[0]>0 and numerator[0]>=0
        zl=isqrt(numerator[0]*D**2//den[1])
        zh=1+isqrt(numerator[1]*D**2//den[0])
        Z=max(zl,l),min(zh,ceil(7*D,12))
        if Z[0]>Z[1]:continue
        atoms=tuple(map(unit,[X,Y,Z]))
        @lru_cache(None)
        def power(i,n):
            if n==0:return (D,D),(0,0)
            if n<0:
                a,b=power(i,-n);return a,scale(b,-1)
            return cmul(atoms[i],power(i,n-1))
        @lru_cache(None)
        def cosine(k):
            u=(D,D),(0,0)
            for i,n in enumerate(k):u=cmul(u,power(i,n))
            return u[0]
        vals={}
        for t,g in raw.items():
            s=(0,0)
            for k,c in g.items():s=add(s,scale(cosine(k),c))
            vals[t]=s
        if any(a>D or b<=0 for a,b in vals.values()):continue
        fixed={}
        for t,(lo,hi) in rank.items():
            if lo==hi and t in vals:
                a,b=vals[t];c,d=fixed.get(lo,(0,D))
                fixed[lo]=max(a,c),min(b,d)
        if any(a>b for a,b in fixed.values()):continue
        if any(all(k in fixed and (a>fixed[k][1] or b<fixed[k][0])
                   for k in range(rank[t][0],rank[t][1]+1)) for t,(a,b) in vals.items()):continue
        assert depth<45
        m=(l+h)//2
        pending.extend([(l,m,depth+1),(m,h,depth+1)])
    return visits


def main():
    count=0
    for J,K,w,r,_ in rows('thirteen_six_seven_ranks.txt'):
        if ''.join(map(str,w))!='2203302201110' or K!=(0,3) or J not in [(0,3),(0,1,2,3)]:continue
        raw=angular_coordinates(J,K,w)
        xs=projection(model(r,raw))
        assert len(xs)==1
        visits=sum(lift(raw,r,X) for X in xs)
        print("shape, abscissae, independent boxes",J,len(xs),visits)
        count+=1
    assert count==2


if __name__=="__main__":main()
