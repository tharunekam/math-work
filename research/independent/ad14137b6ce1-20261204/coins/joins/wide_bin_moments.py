"""Exact power-of-two endpoint upper moments for W >= D, edge-aligned bins."""

from collections import Counter
from functools import cache
from math import comb, isqrt

from finite_bins import histogram, volume


@cache
def volumes(n, m):
    return tuple(volume(n, j) for j in range(m+1))


@cache
def high_pairs(n, m):
    """Adjacent high-layer costs, identifying all costs above m."""
    pairs=Counter({(m+1,0):1})  # q = -1
    cap=lambda v:min(m+1,v)
    for b in range(m+1):
        for t in range(n):
            for x in range(min(n-t-1,m-b)+1):
                a,c=b+x+t,b+x+1
                if min(a,c)<=m:
                    pairs[cap(a),cap(c)] += comb(n-t-1,x)
        pairs[cap(b+n),cap(b+1)] += 1
    pairs.pop((m+1,m+1),None)
    return pairs


@cache
def pair_stats(l, w, m, a, b):
    # q-major W-block; for D-aligned low bins j, g(j)=new minus old
    # mass on the chunk of low W-residues [jD,(j+1)D).
    low=volumes(l,m)
    get=lambda k: low[k] if k>=0 else 0
    @cache
    def rec(remaining, ones):
        if ones>m-min(a,b):
            return (0,0,0)
        if remaining==0:
            return (get(m-b-ones)-get(m-a-ones),0,0)
        g1,f1,f1sq=rec(remaining-1,ones)
        g2,f2,f2sq=rec(remaining-1,ones+1)
        half=1 << (remaining-1)
        return (g1+g2,f1+f2+half*g1,f1sq+f2sq+2*g1*f2+half*g1*g1)
    steps=1 << (w-l)
    g,f,fsq=rec(w-l,0)
    base=volume(w,m-a)
    if g>0:
        f += g
        fsq += g*g
    return steps*base+f,steps*base*base+2*base*f+fsq


def moments(s, m, l, w):
    if w<=l:
        hist=histogram(s,m,l,w)
        return sum(x*n for x,n in hist.items()),sum(x*x*n for x,n in hist.items())
    a1=a2=0
    for (a,b),reps in high_pairs(s-w,m).items():
        p,q=pair_stats(l,w,m,a,b)
        a1+=p*reps
        a2+=q*reps
    return a1,a2


if __name__=='__main__':
    # Compare against direct upper endpoints on small input.
    for s in range(3,9):
        for m in range(1,4):
            E={0}
            for _ in range(m):
                E.update(x+(1<<d) for x in tuple(E) for d in range(s+1))
            for l in range(1,s-1):
                D=1<<l
                for w in range(l+1,s):
                    W=1<<w
                    row=[]
                    for j in range(-W//D, max(E)//D+1):
                        x=j*D
                        row.append(max(sum(x+d<=e<x+d+W for e in E) for d in (0,D)))
                    assert moments(s,m,l,w)==(sum(row),sum(v*v for v in row)),(s,m,l,w)
    print('Exact two endpoint moments match direct dyadic-bin enumeration.')
