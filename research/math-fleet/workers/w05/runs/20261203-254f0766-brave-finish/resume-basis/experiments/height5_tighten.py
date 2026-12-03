"""Probe early height-five gates with maximal fully forbidden bins and exact shortest windows."""
from fractions import Fraction
from functools import cache
from math import ceil
from height6_weighted import masks,signature,weights
from height6_band_probe import R3,R4
from collections import Counter
import sys
@cache
def bans(s,milli):
    B=1<<s;bits=min(s,17);fbd=0;limit=1<<bits
    for k in range(1,5):
        pos,rev=signature(bits,k)
        for u in masks(bits,k):
            side=u;good=True
            while side:
                p=side&-side;j=s-p.bit_length()+1;t=side.bit_count()
                if t>=3:
                    table=R3 if t==3 else R4
                    if j<min(table) or Fraction(side,B)+table[min(j,max(table))]>=Fraction(milli,1000):good=False;break
                side-=p
            if good:fbd|=pos>>u|rev>>(limit-u)
    z=~(fbd|1);return (z&-z).bit_length()-1
@cache
def spectrum(s):return sorted((b<<s)+u for b in range(3) for k in range(5-b) for u in masks(s,k))

def segments(s,W):
    ev=Counter();r=spectrum(s)
    for x in r:ev[-x]+=1;ev[W-x]-=1
    v=0;res=[];xs=sorted(ev)
    for l,r in zip(xs,xs[1:]):
        v+=ev[l]
        if v:res.append((l,r,v))
    return res

def best(s,milli,W):
    d=bans(s,milli);seg=segments(s,W)
    candidates=[(sum(b*n for b,n in weights(seg,d,(i*d)//32).items()),i*d//32) for i in range(32)]
    u,sh=min(candidates);return (s,W,d,sh,milli,u)

if __name__=='__main__':
    for s in range(14,18):
        for m in [760,800,850,900,950,980]:
            k=bans(s,m);res=[]
            for W in [513,641,769,1025,1281,1537,2049,3073]:
                row=best(s,m,W)
                if row[-1]<W:res.append(row);break
            print(s,m,k,res,flush=True)
