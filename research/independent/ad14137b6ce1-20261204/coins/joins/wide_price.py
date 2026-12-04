"""Quadratic integer-price sums on exact dyadic endpoint weights, W>=D."""
from functools import cache
from fractions import Fraction
from math import isqrt
from wide_bin_moments import high_pairs,volumes,moments
from finite_bins import dual_bound,histogram,volume


@cache
def signature(l,m,a,b):
    low=volumes(l,m)
    def lookup(k):return low[k] if k>=0 else 0
    @cache
    def summary(k,ones):
        # Sum of edge increments and sum of all left-hand prefix increments.
        if ones>m-min(a,b):return 0,0
        if k==0:return lookup(m-b-ones)-lookup(m-a-ones),0
        L,lf=summary(k-1,ones);R,rf=summary(k-1,ones+1)
        return L+R,lf+rf+(L<<(k-1))
    return summary


def pair_price(l,w,m,a,b,p,scale):
    summary=signature(l,m,a,b)
    def rec(k,ones,base):
        total,left=summary(k,ones)
        end=base+total
        lo,hi=sorted((base,end))
        t=(lo*scale+p-1)//p
        tmax=(hi*scale+p-1)//p
        if t==tmax or k==0:
            if k==0:t=tmax
            # If weights rise, use the right endpoint. Their total differs
            # from the left endpoint total by the full interval increment.
            count=1<<k
            weights=count*base+left+max(total,0)
            return scale*t*weights-count*p*t*(t-1)//2
        step,_=summary(k-1,ones)
        return rec(k-1,ones,base)+rec(k-1,ones+1,base+step)
    return rec(w-l,0,volume(w,m-a))


def wide_dual(s,m,l,w,bad):
    if w<=l:return dual_bound(histogram(s,m,l,w),bad),None
    S1,S2=moments(s,m,l,w)
    if not bad:return S1,0
    K=2*bad
    scale=64
    p0=max(1,isqrt(scale*scale*S2//(2*K)))
    pairs=high_pairs(s-w,m)
    def evalat(p):
        v=K*p
        for (a,b),cnt in pairs.items():
            v+=cnt*pair_price(l,w,m,a,b,p,scale)
        return v//scale
    pp={max(1,a*p0//b) for a,b in [(1,2),(2,3),(4,5),(1,1),(5,4),(3,2),(2,1)]}
    return min((evalat(p),p) for p in pp)


if __name__=='__main__':
    from collections import Counter
    for s in (5,8):
        for m in (2,3):
            E={0}
            for _ in range(m):E.update(x+(1<<d) for x in tuple(E) for d in range(s+1))
            for l in range(1,s-1):
                for w in range(l+1,s):
                    D=1<<l;W=1<<w
                    cs=[]
                    for j in range(-W//D,max(E)//D+1):
                        cs.append(max(sum(t<=v<t+W for v in E) for t in (j*D,(j+1)*D)))
                    for p in (12,100,444):
                        x=0
                        for b in cs:
                            t=(64*b+p-1)//p
                            x+=64*b*t-p*t*(t-1)//2
                        y=sum(n*pair_price(l,w,m,a,b,p,64) for (a,b),n in high_pairs(s-w,m).items())
                        assert x==y,(s,m,l,w,p,x,y)
    print('All finite direct endpoint-price sums matched.')
