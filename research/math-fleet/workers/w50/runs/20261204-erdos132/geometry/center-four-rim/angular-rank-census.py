"""Affine phase census for four distinct rim sites and their unit center.

Angles are in turns with the first rim point at zero. Chord equality is
equality of the angular differences up to sign and integral translation.
The radial color corresponds to the chord at one sixth of a turn.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations,product
import json
ZERO=(0,0,0,0)
P=[ZERO]+[tuple(int(j==i) for j in range(4)) for i in range(3)]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
H=[(0,0,0,F(1,6))]+[sub(P[j],P[i]) for i,j in combinations(range(4),2)]

def rref(R,row):
    a=list(map(F,row))
    v=[next(i for i in range(3) if r[i]) for r in R]
    for i,r in zip(v,R):
        if a[i]:
            m=a[i];a=[x-m*y for x,y in zip(a,r)]
    i=next((j for j in range(3) if a[j]),None)
    if i is None:return None
    m=a[i];a=tuple(x/m for x in a)
    r=[tuple(x-t[i]*y for x,y in zip(t,a)) if t[i] else t for t in R]
    r.append(a)
    return tuple(sorted(r,key=lambda t:next(j for j in range(3) if t[j])))

def char(R,z):
    a=list(z)
    for t in R:
        i=next(i for i in range(3) if t[i])
        m=a[i]
        if m:a=[x-m*y for x,y in zip(a,t)]
    a[3]%=1;return tuple(a)

def census(record=None):
    current={()};levels=[]
    for rank in range(4):
        groups=defaultdict(int);example={};nxt=set()
        for R in current:
            if any(char(R,z)==ZERO for z in H[1:]):continue
            if rank==3 and any(not(0<=-t[3]<1) for t in R):continue
            colors={}
            for z in H:
                v=char(R,z);w=tuple(-t for t in v[:3])+((-v[3])%1,)
                colors.setdefault(min(v,w),z)
            n=len(colors);groups[n]+=1
            if record is not None:record(R,3-rank,n)
            if n not in example:example[n]=[[str(x) for x in r] for r in R]
            if rank==3:continue
            for a,b in combinations(colors.values(),2):
                for z in (sub(a,b),plus(a,b)):
                    for shift in (-1,0,1):
                        row=z[:3]+(z[3]-shift,)
                        k=rref(R,row)
                        if k is not None:nxt.add(k)
        levels.append(dict(dimension=3-rank,distinct_flats=len(current),generic_palette_histogram=dict(sorted(groups.items())),examples=example))
        current=nxt
    return levels
if __name__=='__main__':
    q=census()
    assert [min(r['generic_palette_histogram']) for r in q]==[7,5,4,3]
    print(json.dumps(q,separators=(',',':')))
