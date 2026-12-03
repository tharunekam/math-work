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
    hi=min(g,min(s for n,s in params)); lo=min(max(0,g-(n-s)) for n,s in params)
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

def check(g,pts,ds,hs,skip_hinges=False):
    a,us=envelope(g,pts)
    b,vs=envelope(g,[(n,2*n-2-2*s) for n,s in pts])
    if all(all(grid[u][v]>=0 for u in range(a,a+len(us)) for v in range(b,b+len(vs)))
            for d,grid in ds):
        return 'pointwise'
    def good(grid):
        return min_upper([[grid[u+a][v+b]*x*y for v,y in enumerate(vs)] for u,x in enumerate(us)])==0
    if not skip_hinges and all(good(x) for x in hs):
        return 'hinge'
    if all(good(grid) for d,grid in ds if d<=2*(a+len(us)-1)+b+len(vs)-1):
        return 'degree'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('g',type=int);ap.add_argument('h',type=int);ap.add_argument('--caps',action='store_true');ap.add_argument('--direct-caps',action='store_true');ap.add_argument('--witness',type=Path);ap.add_argument('--all-degrees',action='store_true');ap.add_argument('--skip-moderate',action='store_true')
    args=ap.parse_args()
    sink = args.witness.open("w") if args.witness else None
    for g in range(args.g,args.h+1):
        ds,hs=densities(g)
        limits=[g,g]
        if args.caps or args.direct_caps:
            neg={(i,j) for rows in [x[1] for x in ds]+([] if args.direct_caps else hs) for i,row in enumerate(rows) for j,v in enumerate(row) if v<0}
            limits=[max(z[i] for z in neg) for i in (0,1)]
        classes=defaultdict(list)
        for n in range(max(5,g),229):
            if n<40 and g>n-2:continue
            if args.skip_moderate and g>=15 and n>=40 and 8*n*(g-1)**(2*g)>=(n+2)*g**(2*g):continue
            for s in range((n-1)//2,n):
                b=2*n-2-2*s
                if b<n and 34*(s-1)<31*(n-1):
                    classes[min(limits[0],s),min(limits[1],b)].append((n,s))
        totals=Counter()
        def rec(ls):
            method=check(g,ls,ds,hs,args.all_degrees)
            if method:
                totals[method]+=1;totals['covered']+=len(ls)
                if sink:
                    a,us=envelope(g,ls);b,vs=envelope(g,[(n,2*n-2-2*s) for n,s in ls])
                    byk=defaultdict(list)
                    for n,s in ls:byk[n-s].append(n)
                    intervals=[]
                    for k,ns in sorted(byk.items()):
                        first=last=None
                        for n in sorted(ns):
                            if last is not None and last+1!=n:
                                intervals.append([k,first,last]);first=None
                            if first is None:first=n
                            last=n
                        intervals.append([k,first,last])
                    row=dict(g=g,method=method,lower=[a,b],upper=[a+len(us)-1,b+len(vs)-1],
                             caps=limits,intervals=intervals)
                    if method!='pointwise':row.update(us=us,vs=vs)
                    sink.write(json.dumps(row,separators=(',',':'))+'\n')
                return
            if len(ls)==1:raise ValueError((g,ls))
            ls.sort(key=lambda x:Q(x[1],x[0]))
            k=len(ls)//2
            rec(ls[:k]);rec(ls[k:])
        for ls in classes.values():rec(ls)
        print(json.dumps(dict(g=g,classes=len(classes),**totals)),flush=True)
if __name__=='__main__':main()
