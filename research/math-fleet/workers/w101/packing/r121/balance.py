"""Fit reusable rectangular dissections to a complete oblong prefix by integer balance."""
import argparse
import json
import subprocess
import sys
from collections import Counter
from itertools import combinations
from math import isqrt

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from lift import SEEDS, families
from complements import load_catalog, r121_rows

def check_box(width,height,placements):
    if sum(w*h for _,x,y,w,h in placements)!=width*height:
        raise ValueError("Mismatched area")
    for k,x,y,w,h in placements:
        if min(w,h)!=k or abs(w-h)!=1 or min(k,x,y)<0 or k==0 or x+w>width or y+h>height:
            raise ValueError("Invalid tile geometry")
    for (_,x,y,w,h),(_,X,Y,W,H) in combinations(placements,2):
        if not (x+w<=X or X+W<=x or y+h<=Y or Y+H<=y):
            raise ValueError("Two tiles overlap")

def build_pool(solver,cap,catalog):
    patches={}
    def add(child,side,g):
        # A consumed label is strictly larger than every element in its expansion.
        labels=tuple(sorted(b[0] for b in g))
        if labels[-1]>cap or (child and labels[-1]>=child):return
        key=child,side,labels
        if key not in patches:
            check_box(side,side+bool(child),g)
            patches[key]=g
    for k in range(2,cap+1):
        # Two k-by-2k rectangles assembled from virtual copies of k-1 and k.
        add(0,2*k,[(k-1,0,0,k,k-1),(k,0,k-1,k,k+1),
                   (k-1,k,0,k,k-1),(k,k,k-1,k,k+1)])
    for k in range(2,cap+1):
        for j in range(1,k):
            for w,h in [(j,j+1),(j+1,j)]:
                if k%w or (k+1)%h or k*(k+1)//(w*h)>12:continue
                add(k,k,[(j,x,y,w,h) for x in range(0,k,w) for y in range(0,k+1,h)])
    for seed in SEEDS:
        labels=[k for k in range(1,20) if seed&(1<<(k-1))]
        side=isqrt(sum(k*(k+1) for k in labels))
        out=subprocess.check_output([solver,str(side),"2000000",*map(str,labels)],text=True).splitlines()
        if not out[0].startswith("WITNESS"):continue
        base=[tuple(map(int,r.split())) for r in out[1:]]
        for mode in (0,1):
            for axis in (None,0,1):
                for s,inv,g in families(side,base,cap,axis,mode,False):
                    if mode and s>cap:continue
                    add(s if mode else 0,s,g)
    for (side,labels),(index,t) in r121_rows(catalog,cap).items():
        rec=catalog['records'][index]
        rects=[]
        for base,offset in zip(catalog['base'],rec['offset']):
            x,y,w,h=[a*t+b for a,b in zip(base,offset)]
            rects.append((min(w,h),x,y,w,h))
        add(0,side,rects)
    return patches

def expand(keys,patches,counts,n):
    squares=[]
    live=[]
    for key,q in zip(keys,counts):
        if key[0]:continue
        for _ in range(q):
            side=key[1]
            squares.append(side); idx=len(squares)-1
            live.extend((idx,*tile) for tile in patches[key])
    for key,q in sorted(zip(keys,counts),key=lambda z:-z[0][0]):
        k=key[0]
        if not k:break
        for _ in range(q):
            idx=next(i for i,tile in enumerate(live) if tile[1]==k)
            group,_,x,y,w,h=live.pop(idx)
            for lab,X,Y,W,H in patches[key]:
                u,v,ww,hh=(X,Y,W,H) if w==k else (Y,X,H,W)
                live.append((group,lab,x+u,y+v,ww,hh))
    assert len(squares)>=2 and sorted(r[1] for r in live)==list(range(1,n+1))
    out=[]
    for i,s in enumerate(squares):
        pieces=[t[1:] for t in live if t[0]==i]
        check_box(s,s,pieces)
        out.append({'side':s,'tiles':pieces})
    return out

def solve(patches,low,high,cap,seconds):
    ns=[n for n in range(low,high+1) if n%4!=1]
    keys=list(patches)
    rr=[];cc=[];vv=[]
    # Each column is a geometrically checked square or oblong recipe.
    for j,(parent,side,labels) in enumerate(keys):
        c=Counter(labels)
        if parent:c[parent]-=1
        for k,x in c.items():rr.append(k-1);cc.append(j);vv.append(x)
        if not parent:rr.append(cap);cc.append(j);vv.append(1)
    for j,n in enumerate(ns,len(keys)):
        for k in range(n): rr.append(k);cc.append(j);vv.append(-1)
        rr.append(cap+1);cc.append(j);vv.append(1)
    A=coo_matrix((vv,(rr,cc)),shape=(cap+2,len(keys)+len(ns))).tocsc()
    low_bounds=np.r_[np.zeros(cap),2,1];up_bounds=np.r_[np.zeros(cap),np.inf,1]
    largest=high*(high+1)*(high+2)//3
    max_use=np.array([largest//(s*(s+bool(parent))) for parent,s,_ in keys]+[1]*len(ns),dtype=float)
    objective=np.zeros(A.shape[1])
    result=milp(objective,integrality=np.ones(A.shape[1]),bounds=Bounds(np.zeros(A.shape[1]),max_use),
                constraints=LinearConstraint(A,low_bounds,up_bounds),options={'time_limit':seconds,'presolve':True})
    summary={'range':[low,high],'status':int(result.status),'message':str(result.message)}
    if result.x is not None:
        counts=np.rint(result.x).astype(int); balance=A@counts
        if np.all(counts>=0) and np.all(balance>=low_bounds) and np.all(balance<=up_bounds):
            chosen=ns[np.flatnonzero(counts[len(keys):])[0]]
            summary['witness']={'n':chosen,'squares':expand(keys,patches,counts[:len(keys)],chosen)}
    return summary

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('solver');parser.add_argument('--cap',type=int,default=96)
    parser.add_argument('--low',type=int,default=39);parser.add_argument('--high',type=int,default=60)
    parser.add_argument('--seconds',type=int,default=60)
    args=parser.parse_args()
    if not 1<=args.low<=args.high<=args.cap:raise ValueError('Invalid prefix interval')
    pool=build_pool(args.solver,args.cap,load_catalog())
    print(json.dumps({'square_templates':sum(k[0]==0 for k in pool),'oblong_replacements':sum(k[0]!=0 for k in pool)}),flush=True)
    print(json.dumps(solve(pool,args.low,args.high,args.cap,args.seconds)),flush=True)
