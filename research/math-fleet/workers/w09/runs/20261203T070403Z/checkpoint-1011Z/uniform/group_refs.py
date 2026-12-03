"""Compress finite dimensions using pointwise edge-odds envelopes."""
from math import gcd
from fractions import Fraction as Q
from functools import reduce
from collections import defaultdict,Counter
from pathlib import Path
import argparse,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'root/finite_top'))
from check import densities,min_upper

def envelope(g,params):
    hi=min(g,params[0][1]); lo=min(max(0,g-(n-s)) for n,s in params)
    ratios=[]
    for i in range(lo,hi):
        x,y=0,0
        for n,s in params:
            den=n-s-g+i+1
            if den>0 and (not y or (s-i)*y<x*den):
                x,y=s-i,den
        assert x>0 and y>0
        ratios.append(Q((g-i)*x,(i+1)*y))
    w=[1]
    for r in ratios:w.append(w[-1]*r)
    from math import lcm
    den=lcm(*(Q(t).denominator for t in w))
    w=[int(t*den) for t in w]
    common=reduce(gcd,w)
    return lo,[t//common for t in w]

def check(g,pts,ds,hs):
    a,us=envelope(g,pts)
    b,vs=envelope(g,[(n,2*n-2-2*s) for n,s in pts])
    def good(grid):
        return min_upper([[grid[u+a][v+b]*x*y for v,y in enumerate(vs)] for u,x in enumerate(us)])==0
    if all(good(x) for x in hs):
        return 'hinge'
    if all(good(grid) for d,grid in ds if d<=2*(a+len(us)-1)+b+len(vs)-1):
        return 'degree'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('g',type=int);ap.add_argument('h',type=int)
    args=ap.parse_args()
    for g in range(args.g,args.h+1):
        classes=defaultdict(list)
        for n in range(max(5,g),229):
            if n<40 and g>n-2:continue
            for s in range((n-1)//2,n):
                b=2*n-2-2*s
                if b<n and 34*(s-1)<31*(n-1):
                    classes[min(g,s),min(g,b)].append((n,s))
        ds,hs=densities(g)
        totals=Counter()
        def rec(ls):
            method=check(g,ls,ds,hs)
            if method:
                totals[method]+=1;totals['covered']+=len(ls);return
            if len(ls)==1:raise ValueError((g,ls))
            ls.sort(key=lambda x:Q(x[1],x[0]))
            k=len(ls)//2
            rec(ls[:k]);rec(ls[k:])
        for ls in classes.values():rec(ls)
        print(json.dumps(dict(g=g,classes=len(classes),**totals)),flush=True)
if __name__=='__main__':main()
