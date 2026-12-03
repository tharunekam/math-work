"""Exact local marker band bounds at height six; completed gates require numerator<W."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb,isqrt
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[3]
D=ROOT/'coin'/'resume-departure'; A=ROOT/'publication-audit'
R4={int(k):Fraction(v) for k,v in json.loads((A/'height4-tight-room.json').read_text())['room'].items()}
R5={int(k):Fraction(v) for k,v in json.loads((D/'height5_corridor.json').read_text())['room'].items()}
R3={j:Fraction(v,1000) for j,v in {7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117,18:116}.items()}
@cache
def old_height(j,room):
    for a,R in [(5,R5),(4,R4),(3,R3)]:
        if j>=min(R) and room>R[min(j,max(R))]:return a
    return 2

@cache
def compositions(sizes,h):
    if not sizes: return [()] if h==0 else []
    return [(t,)+rest for t in range(min(h,sizes[0])+1) for rest in compositions(sizes[1:],h-t)]

def band_bound(s,ws,width,room,spacing=1):
    W=1<<width
    assert sum(ws)<=width
    sizes=tuple(ws)+(s-sum(ws),)
    K=min((1+isqrt(1+48*2**s))//2,1+3*(1<<s)//spacing)
    # Unconditional small signed covers for any delta<2^m. With no
    # carry (the plain forward walk), its upper start remains within tested sites.
    # Signed walks may add one carry digit just above the band and cost reserve.
    gates=[];top=0
    for m in ws:
        top+=m
        forward=old_height(s-top+1,room)-m
        # Exact small signed alternatives can be supplied by exhaustive masks.
        t,high=signed_cover(m)
        signed=old_height(s-(top-m+high),room-Fraction((1<<(high+1))*(1<<(top-m)),1<<s))-t
        gates.append(max(forward,signed))
    result=Fraction(); counts=[Fraction() for _ in range(6)]
    for a in range(6):
        for bits in compositions(sizes,a):
            G=(min(2,5-a)+1)*K
            J=Fraction()
            for e,k in zip(bits,sizes):G*=comb(k,e);J+=Fraction(e*e,k) if k else 0
            best=Fraction(G)
            for m,e,g in zip(ws,bits,gates):
                cap=a-g-1
                if J>cap:
                    centers=(a-cap)//(J-cap)
                    # Combine all admissible numbers of B copies in this type:
                    # if centers differ and B counts differ, do not cancel them.
                    # Thus count each admissible b separately in the local bound.
                    cb=min(2,5-a)+1
                    best=min(best,Fraction(W,1<<m)*centers*comb(m,e)*cb)
            counts[a]+=best
        result+=counts[a]
    return result/W,[round(float(x/W),3) for x in counts]

@cache
def signed_cover(m):
    # d=P−V, with sign masks; complete enumeration has low m ordinary bits
    # plus a single positive carry at bit m. Returns uniform bit and row limits.
    limit=1<<m
    for t in range(1,m+1):
        plus=[z for z in range(2*limit) if z.bit_count()<=t]
        minus=[z for z in range(limit) if z.bit_count()<=t]
        have={x-y for x in plus for y in minus if 0<=x-y<limit}
        if len(have)==limit:return t,m

if __name__=='__main__':
    for s in range(19,27):
        out=[]
        for widths in [(i,) for i in range(1,9)]+[(i,i) for i in range(1,7)]+[(i,)*3 for i in range(1,5)]+[(2,3,4),(3,4,5),(4,5)]:
            if sum(widths)>s-4:continue
            a,cs=band_bound(s,widths,s-4,Fraction(1));out.append((a,widths,cs))
        best=min(out); print(s,round(float(best[0]),5),best[1],best[2],flush=True)
