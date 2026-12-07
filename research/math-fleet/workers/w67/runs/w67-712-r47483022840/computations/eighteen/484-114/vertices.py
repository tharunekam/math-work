"""Enumerate the vertex types admitted by single-clone and deletion bounds."""

from dataclasses import dataclass, asdict
from functools import lru_cache
import json
from pathlib import Path
from itertools import product
from math import comb

import envelope

ROOT=Path(__file__).resolve().parent
planes=json.loads((ROOT/'envelope.json').read_text())

@lru_cache(None)
def cap(n,a,h):
    base=envelope.raw(n,a,h)
    if h>envelope.MAXH:return base
    for pa,ph,pe,lim in planes[str(n-1)]:
        base=min(base,(n*lim-pa*(n-2)*a-ph*(n-3)*h)//((n-3)*pe))
    return base

@dataclass(frozen=True)
class Vertex:
    u:int
    g:int
    s:int
    h:int
    b:int
    p:int
    q:int
    x:int

CASES=[(25,-1,7,10),(25,2,4,13),(26,0,6,12)]

def atoms(h,exception,positive,zeros):
    by_group=[]
    for group,number in enumerate([positive,zeros,1 if exception else 0]):
        if not number:continue
        u=[1,0,exception][group]
        out=[]
        for g,s,b,x in product(range(5-u),range(10 if h==25 else 25),range(3,8),
                               range(2 if exception and group!=2 else 1)):
            incidence=h-21+g-s
            if incidence<0 or incidence>h:continue
            if 5*b>25+2*g-s or cap(17,97+b,h-incidence)<404-g:continue
            w=5*b-14-u*(u+1)//2-incidence-g
            p=w-exception*x
            q=11-b-u-p-x
            if not (0<=p<=positive-(group==0) and 0<=q<=zeros-(group==1)):continue
            out.append(Vertex(u,g,s,incidence,b,p,q,x))
        by_group.append(out)
    return by_group

if __name__=='__main__':
    for case in CASES:
        groups=atoms(*case)
        print(case,[len(t) for t in groups])
        for i,z in enumerate(groups):
            print('group',i,'b range',min(v.b for v in z),max(v.b for v in z),
                  'g0 tuples',sorted(set((v.b,v.s) for v in z if v.g==0)))
