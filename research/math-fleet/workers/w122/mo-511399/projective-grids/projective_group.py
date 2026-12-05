"""Search projective images of short rational subgroup words on known marked cubics."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from collections import defaultdict
import json,sys
from projective_grid import grids


def marked_points(abc,marks,radius):
    a,b,c=abc
    roots=[-a*b,-a*c,-b*c]
    A=-sum(roots);B=sum(u*v for u,v in combinations(roots,2))
    scale=a*b*c
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;X,Y=Q
        if x==X:
            if y+Y==0:return None
            slope=(3*x*x+2*A*x+B)/(2*y)
        else:slope=(Y-y)/(X-x)
        new=slope*slope-A-x-X
        return new,slope*(x-new)-y
    seeds=[]
    for x in [0]+list(marks):
        y2=prod(1+t*x for t in abc);y=isqrt(y2);assert y*y==y2
        seeds.extend([(F(scale*x),F(scale*y)),(F(scale*x),F(-scale*y))])
    visited={None};layer={None}
    for j in range(radius):
        more={add(p,q) for p in layer for q in seeds}-visited
        visited.update(more);layer=more
    tors=[None]+[(F(t),F(0)) for t in roots]
    out=set()
    for p in visited:
        for T in tors:
            z=add(p,T)
            if z and z[0]>0:
                assert z[1]**2==prod(z[0]-e for e in roots)
                out.add(z[0]/scale)
    return sorted(out)


def shape(a,c,u,v):
    return (1+a*u)*(1+c*v)/((1+c*u)*(1+a*v))


def middle(a,b,x,y,S):
    top=S.numerator*(1+a*y)-S.denominator*(1+a*x)
    bot=S.denominator*y*(1+a*x)-S.numerator*x*(1+a*y)
    if bot<=0:return None
    c,r=divmod(top,bot)
    return c if not r and a<c<b else None


def run(row,anchor_count,cap,radius):
    abc=row['abc'];a,b,c=abc
    points=marked_points(abc,row['marks'],radius)
    anchors=set(F(x)for x in row['marks'])
    anchors.update(sorted((x for x in points if x.denominator!=1),
                   key=lambda x:(max(x.numerator,x.denominator),x))[:anchor_count])
    targets=defaultdict(set);seen=set()
    pairs=height_skip=divisor_skip=grids_total=0
    for u,v in combinations(sorted(anchors),2):
        R=shape(a,c,u,v);S=shape(a,b,u,v)
        M,N=R.numerator,R.denominator
        if (N-1)//(M-N)==0:continue
        pairs+=1
        if max(len(str(N)),len(str(M-N)))>21:height_skip+=1;continue
        cutoff,cells,held,out=grids(M,N,cap,30000)
        divisor_skip+=held;grids_total+=len(out)
        for lo,hi,x,y in out:
            for ua,ca,cc,sinner in [(u,a,c,S),(v,c,a,R/S)]:
                mid=middle(lo,hi,x,y,sinner)
                if mid is None:continue
                d=gcd(gcd(lo,mid),hi);target=(lo//d,mid//d,hi//d)
                key=(target,ua,ca,cc,lo,hi,x)
                if key in seen:continue
                seen.add(key)
                def square_at(n):
                    f=prod(1+h*n for h in target)
                    return isqrt(f)**2==f
                if not square_at(d*x)or not square_at(d*y):continue
                for z in points:
                    T=shape(ca,cc,ua,z)
                    top=T.numerator*(1+hi*x)-T.denominator*(1+lo*x)
                    bot=T.denominator*hi*(1+lo*x)-T.numerator*lo*(1+hi*x)
                    if bot==0:continue
                    n,rem=divmod(d*top,bot)
                    if not rem and n>0 and square_at(n):targets[target].add(n)
    return [abc,len(points),len(anchors),pairs,height_skip,divisor_skip,grids_total,len(seen),
            [[a,sorted(h)]for a,h in sorted(targets.items())]]


if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1]).read_text())
    for row in rows:
        print(json.dumps(run(row,*map(int,sys.argv[2:])),separators=(',',':')),flush=True)
