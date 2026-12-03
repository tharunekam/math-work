"""Exact protected-difference tables and weighted-bin duals for finite height-six stages."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from height6_band_probe import old_height
import argparse,json

@cache
def masks(bits,k):
    return [sum(1<<i for i in js) for js in combinations(range(bits),k)]

@cache
def bitmap(vals):
    buf=bytearray((max(vals,default=0)//8)+1)
    for v in vals:buf[v//8] |= 1<<(v%8)
    return int.from_bytes(buf,'little')

@cache
def signature(bits,k):
    vals=tuple(v for j in range(k+1) for v in masks(bits,j));limit=1<<bits
    return bitmap(vals),bitmap(tuple(limit-v for v in vals))

@cache
def banned(s,bits,milli):
    B=1<<s;limit=1<<bits;forbidden=0;room=Fraction(milli,1000)
    for k in range(1,6):
        f,r=signature(bits,k)
        for u in masks(bits,k):
            subset=u; valid=True
            # Add highest bit first. For each suffix ending with bit p, inspect
            # its actual room; a failure would give the previous applicable ray.
            while subset:
                p=subset&-subset;j=s-p.bit_length()+1;cnt=subset.bit_count()
                if cnt>2 and (cnt>j or old_height(j,room-Fraction(subset,B))<cnt):
                    valid=False;break
                subset-=p
            if valid:forbidden |= (f>>u)|(r>>(limit-u))
    return forbidden & ~1

@cache
def actual(s):
    B=1<<s
    return sorted(b*B+u for b in range(3) for k in range(6-b) for u in masks(s,k))

@cache
def segments(s,W):
    events=Counter()
    for u in actual(s):events[-u]+=1;events[W-u]-=1
    xs=sorted(events);z=0;out=[]
    for x,y in zip(xs,xs[1:]):
        z+=events[x]
        if z:out.append((x,y,z))
    return out

def weights(segs,d,shift):
    edges={};interior=Counter()
    for x,y,level in segs:
        l=(x+shift)//d;r=(y-1+shift)//d
        edges[l]=max(level,edges.get(l,0))
        if r>l:
            edges[r]=max(level,edges.get(r,0))
            if r>l+1:interior[level]+=r-l-1
    interior.update(edges.values());return interior

def certify(s,W,d,shift,sep):
    K=2*(d-1-(sep & ((1<<d)-1)).bit_count());bins=weights(segments(s,W),d,shift)
    if not K:return (sum(b*n for b,n in bins.items()),0,1,K)
    bins=list(bins.items());den=128
    def cost(p):
        v=p*K
        for b,n in bins:
            k=(den*b+p-1)//p;v+=n*(den*b*k-p*k*(k-1)//2)
        return v//den
    lo,hi=1,den*max(b for b,n in bins)
    while hi-lo>5:
        x=lo+(hi-lo)//3;y=hi-(hi-lo)//3
        if cost(x)<cost(y):hi=y
        else:lo=x
    p=min(range(lo,hi+1),key=cost)
    return cost(p),p,den,K

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('s',type=int);parser.add_argument('e',type=int);parser.add_argument('milli',type=int);parser.add_argument('--bits',type=int,default=19);v=parser.parse_args()
    s,bits,milli=v.s,min(v.s,v.bits),v.milli;sep=banned(s,bits,milli);missing=((~(sep|1))&(sep+2)).bit_length()-1 if False else ((~(sep|1))&-(~(sep|1))).bit_length()-1
    print('s',s,'bits',bits,'reserve',milli,'first allowed',missing,flush=True)
    W=2**(s-v.e)+1;best=None
    for d in sorted({missing,19093,32768,65536,87381,131072,196608,262144,305749,393216}):
        if d<=0:continue
        for shift in [0,d//2]:
            ub,p,den,K=certify(s,W,d,shift,sep);z=(ub,d,shift,p,den,K)
            if best is None or z<best:best=z
    print('best',s,W,best,'ratio',best[0]/W,flush=True)
