"""Exact integer positive normalizations of rational D(1) marked rectangles.

Run python rational_rectangles.py --height 20. Add --source-file skoro4.txt
for the Dujella/Kazalicki/Petricevic near-septuples. The five enumerated
Gibbs configurations and the Piezas parameterization are documented at
https://dujella.github.io/ratio.html (section 5.2).
"""
import argparse
import json
import re
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path

GIBBS = [
    ("81/1400 5696/4725 2875/168 4928/3", "98/27 104/525 96849/350 1549429/1376646 3714303488/6103383075 7694337252154322/1857424629984075"),
    ("152/357 2665/2856 3906/17 1224/12943", "1519/408 4505/168 1959335/7824984 13303605/1077512 73026883629/17054089928 515358540182255/7116911275416"),
    ("243/560 1147/5040 1100/63 7820/567 95/112", "38269/6480 196/45"),
    ("7657/420 480/91 441/260 425/1092 191840/273", "13/105 43953/39605"),
    ("518/45 7344/185 4004/1665 25900/690561 216/185", "100/333 166600/37"),
]

def square(n):
    return n>=0 and isqrt(n)**2==n

def rational_square(z):
    return square(z.numerator) and square(z.denominator)

def piezas(t):
    p=t*t-2*t-1
    q=t*t+2*t-1
    w=4*t*(t*t-1)
    return (p*(t*t+2*t+3)*(3*t*t-2*t+1)/(w*q),w*p/q**3,w*q/p**3,
            q*(t*t-2*t+3)*(3*t*t+2*t+1)/(w*p),
            (-t**5+14*t**3-t)/(t**6-7*t**4+7*t**2-1),
            (3*t**6-13*t**4+13*t**2-3)/(4*t*(t**4-6*t**2+1)))

def shape(a,c,u,v):
    return (1+a*u)*(1+c*v)/((1+c*u)*(1+a*v))

def square_input(abc,n):
    return square(prod(1+t*n for t in abc))

def source_models(core,extra,transposed):
    all_values=tuple(core)+tuple(extra)
    for i,a in enumerate(core):
        assert all(rational_square(1+a*b) for b in all_values[i+1:])
    for abc in combinations(all_values if transposed else core,3):
        old=(F(0),)+tuple(n for n in all_values if n not in abc and rational_square(prod(1+t*n for t in abc)))
        # This branch assumes all entries in the source rectangle are positive.
        positive=tuple(n for n in old if all(1+t*n>0 for t in abc))
        if len(positive)>=2:
            yield tuple(sorted(abc)),tuple(sorted(positive))

def inverse(core,extra,threshold=2,transposed=False,marked_rows=None):
    out={}; terms=objects=positive=accepted=max_ax=0
    sources=source_models(core,extra,transposed) if marked_rows is None else marked_rows
    for abc,heights in sources:
        for i,u in enumerate(heights):
            for v in heights[i+threshold-1:]:
                R=shape(abc[0],abc[2],u,v)
                M,N=R.as_integer_ratio()
                assert M>N
                delta=M-N
                limit=(N-1)//delta
                objects+=1
                if not limit: continue
                max_ax=max(max_ax,limit)
                positive+=1
                for (A,B,C),start in [(abc,u),(abc[::-1],v)]:
                    h,d=((B-A)*(1+C*start)/((C-A)*(1+B*start))).as_integer_ratio()
                    assert 0<h<d
                    for a in range(1,limit+1):
                        for x in range(1,limit//a+1):
                            U=1+a*x
                            den=(d-h)*x
                            hi=(h*U-1)//den
                            lo=max(1,(h*U-U*hi*(U+x*hi)+den-1)//den)
                            for j in range(lo,hi+1):
                                terms+=1
                                E=h*U-den*j
                                k,r=divmod(d*U*j,E)
                                if r or k<=j: continue
                                b,c=a+j,a+k
                                e=(N-delta*a*x)*c-M*a
                                if e<=0: continue
                                y,r=divmod(M*x*c-N*a*x+delta,e)
                                if r or y<=x: continue
                                g=gcd(a,gcd(b,c))
                                key=(a//g,b//g,c//g)
                                if not square_input(key,g*x) or not square_input(key,g*y): continue
                                accepted+=1
                                dest=out.setdefault(key,set())
                                for z in heights:
                                    m,n=shape(A,C,start,z).as_integer_ratio()
                                    top=g*(m*(1+c*x)-n*(1+a*x))
                                    bottom=n*c*(1+a*x)-m*a*(1+c*x)
                                    if bottom:
                                        height,r=divmod(top,bottom)
                                        if not r and height>0 and square_input(key,height):
                                            dest.add(height)
    return dict(templates=objects,positive_limits=positive,largest_ax=max_ax,
                divisibility_tests=terms,marked_normalizations=accepted,
                models=[[list(k),sorted(v)] for k,v in sorted(out.items())])

def configurations(H,table):
    for i,(a,b) in enumerate(GIBBS):
        yield "Gibbs"+str(i+1),tuple(map(F,a.split())),tuple(map(F,b.split()))
    if table:
        for i,line in enumerate(re.findall(r"\{([^{}]+)\}",table.read_text())):
            vals=tuple(F(x.strip()) for x in line.split(",") if x.strip())
            assert len(vals)==7
            yield "DKP"+str(i+1),vals[:5],vals[5:]
    seen=set()
    for m in range(2,H+1):
        for n in range(1,m):
            if gcd(m,n)!=1: continue
            t=F(m,n)
            try: six=piezas(t)
            except ZeroDivisionError: continue
            if len(set(six))<6 or 0 in six: continue
            signature=tuple(sorted(six))
            if signature in seen: continue
            seen.add(signature)
            yield "t="+str(t),six,()

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--height",type=int,default=20)
    p.add_argument("--threshold",type=int,default=2)
    p.add_argument("--source-file",type=Path)
    p.add_argument("--transposed",action="store_true")
    args=p.parse_args()
    for label,core,extra in configurations(args.height,args.source_file):
        print(json.dumps(dict(source=label,**inverse(core,extra,args.threshold,args.transposed)),separators=(",",":")),flush=True)
