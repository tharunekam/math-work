"""Enumerate signed oblong-square realizations of sampled grid rectangulations."""
from collections import Counter
from itertools import combinations
from math import isqrt
from random import Random
from pathlib import Path
import json,sys
import numpy as np
from nonsquare_rectangle_lifts import models

def layout(g,n,rng):
    rects=[(x,x+1,y,y+1) for y in range(g) for x in range(g)]
    while len(rects)>n:
        matches=[]
        for i,(l,r,b,t) in enumerate(rects):
            for j in range(i):
                L,R,B,T=rects[j]
                if (l==L and r==R and (b==T or t==B)) or (b==B and t==T and (r==L or l==R)):
                    matches.append((i,j,(min(l,L),max(r,R),min(b,B),max(t,T))))
        if not matches:break
        i,j,z=rng.choice(matches);rects.pop(i);rects.pop(j);rects.append(z)
    return sorted(rects)

def edges(rects,axis,split,extent):
    spans=[]
    for l,r,b,t in rects:
        a,z,m,n=(l,r,b,t) if axis==0 else (b,t,l,r)
        spans.extend(((a,m,n),(z,m,n)))
    parent=list(range(len(spans)))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for i,(a,b,c) in enumerate(spans):
        for j in range(i):
            v,w,y=spans[j]
            d=min(c,y)-max(b,w)
            if a==v and (a in (0,extent) or d>0 or (d==0 and not split)):parent[root(i)]=root(j)
    ordered=sorted({root(i) for i in range(len(spans))},key=lambda j:(spans[j][0],j))
    ix={v:j for j,v in enumerate(ordered)}
    return [ix[root(i)] for i in range(len(spans))],len(ordered)
def model(rects,extent,split):
    x,nx=edges(rects,0,split==0,extent);y,ny=edges(rects,1,split==1,extent)
    ribs=tuple((x[i],x[i+1],y[i],y[i+1]) for i in range(0,len(x),2))
    d=nx+ny-3;D=np.zeros((len(ribs),d),dtype=np.int64)
    for i,(l,r,b,t) in enumerate(ribs):
        for j,k,nn,off in ((l,-1,nx,0),(r,1,nx,0),(b,1,ny,nx-2),(t,-1,ny,nx-2)):
            if j==nn-1:D[i,-1]+=k
            elif j>0:D[i,off+j-1]+=k
    return ribs,D,nx,ny

def main():
    seed,num,cap=map(int,sys.argv[1:4]);rng=Random(seed)
    seen=set();new=set();stats=Counter()
    for step in range(num):
        g=rng.choice((4,5,6,7));n=rng.randrange(7,min(18,g*g)+1)
        rects=layout(g,n,rng);m=len(rects)
        if m>20:continue
        for s in (0,1):
            ribs,D,nx,ny=model(rects,g,s)
            key=(nx,ny,tuple(sorted(ribs)))
            if key in seen:continue
            seen.add(key);stats["sampled_topologies"]+=1
            dim=D.shape[1]
            if dim>m:continue
            # Any realized side is the last component of a full-rank cut solution.
            # The floating bound is heuristic only. Every emitted positive passes exact checks.
            P=np.linalg.pinv(D)
            if np.linalg.matrix_rank(D)<dim:stats["singular"]+=1;continue
            lo=isqrt(m*(m+1)*(m+2)//3-1)+1
            if sum(abs(P[-1]))+1e-5<lo:continue
            stats["large_enough"]+=1
            hi=isqrt(sum(k*(k+1) for k in range(cap-m+1,cap+1)))
            for side,pts in models(ribs,D,nx,ny,lo,hi,cap,0,stats):
                mask=sum(1<<(k-1) for k,*_ in pts)
                if mask in new:continue
                new.add(mask)
                print(json.dumps([f'{mask:x}',side,step,s,pts],separators=(',',':')),flush=True)
    print(json.dumps(dict(seed=seed,samples=num,cap=cap,distinct=len(new),counts=stats)),file=sys.stderr)
if __name__=='__main__':main()
