"""Exact minimum unordered half energy on every regular Vega variant."""
from __future__ import annotations
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
import json

def capacities(index, core_deleted, pole_deleted):
    if index < 2 or core_deleted not in (0, 1) or pole_deleted not in (0, 1):
        raise ValueError("expected i >= 2 and two 0/1 deletion flags")
    i, c, p = index, core_deleted, pole_deleted
    a = 3*i-2
    core = [3] * (3*i-1)
    core[0], core[2*i-1] = 1+c, 1-c
    core[i-1] -= c
    hexagon = [a, a-p-c, a-1, a-p, a-c, a-1-p]
    return core, hexagon + [1+p, 1-p]

def outer_edges():
    return [(k, (k+1)%6) for k in range(6)] + [(k, 6+k%2) for k in range(6)] + [(6,7)]

def outer_options(outer, target):
    # Key by selected mass and whether a strictly fractional pivot was used.
    # The affine contribution to the core totals is recorded in each option.
    caps = [2*w for w in outer]
    result = {}
    edges = outer_edges()
    def add(y, partial):
        mass = sum(y)
        if mass <= target:
            slope = tuple(y[k]+y[k+3] for k in range(3))
            intercept = sum(y[i]*y[j] for i,j in edges)
            bucket = result.setdefault((mass, partial), {})
            bucket[slope] = min(bucket.get(slope, intercept), intercept)
    for full in range(256):
        if any(full>>j & 1 and caps[j] == 0 for j in range(8)):
            continue
        y = [w if full>>j & 1 else 0 for j,w in enumerate(caps)]
        add(y,False)
        for j,w in enumerate(caps):
            if full>>j & 1:continue
            for r in range(1,w):
                y[j] = r
                add(y,True)
            y[j] = 0
    return result

def exact_minimum(index, core_deleted=0, pole_deleted=0):
    core, outer = capacities(index,core_deleted,pole_deleted)
    i=index; K=sum(core)+sum(outer)
    # For a state (A,B,C,f), store the smallest accumulated doubled-coordinate
    # core energy. Levels in each of the three original core blocks share t.
    states={(0,0,0,False):0}
    for t in range(i):
        ca,cb,cc=2*core[t],2*core[i+t],(2*core[2*i+t] if t<i-1 else 0)
        moves=[]
        for a,b,c in product(range(ca+1),range(cb+1),range(cc+1)):
            fractional=(0<a<ca)+(0<b<cb)+(0<c<cc)
            if fractional<=1:moves.append((a,b,c,bool(fractional)))
        nxt={}
        for (A,B,C,old_fraction),energy in states.items():
            for a,b,c,new_fraction in moves:
                if (old_fraction and new_fraction) or A+B+C+a+b+c>K:continue
                key=(A+a,B+b,C+c,old_fraction or new_fraction)
                price=energy+b*(A+a)+c*(B+b)+a*C
                if key not in nxt or price<nxt[key]:nxt[key]=price
        states=nxt
    options=outer_options(outer,K)
    best=None
    for (A,B,C,fraction),energy in states.items():
        for outer_fraction in ((False,) if fraction else (False,True)):
            for (a,b,c),outside in options.get((K-A-B-C,outer_fraction),{}).items():
                total=energy+outside+a*A+b*B+c*C
                if best is None or total<best:best=total
    if best is None:raise ValueError("half unavailable")
    return {"index":i,"core_deleted":core_deleted,"pole_deleted":pole_deleted,
            "total":K,"regular_degree":9*i-6-core_deleted-pole_deleted,
            "minimum_fourfold":best, "normalized":str(Fraction(best,4*K*K)),
            "core_states":len(states)}

def polynomial_upper(index,core_deleted,pole_deleted):
    core,outer=capacities(index,core_deleted,pole_deleted)
    i,c,p=index,core_deleted,pole_deleted
    a=3*i-2;K=sum(core)+sum(outer)
    if (i,c,p)==(2,1,1):
        return Fraction(15,29*29)
    r=Fraction(a+1-p+c,2)
    assert 0<=r<=outer[5] and sum(core[:i])+outer[1]+outer[2]+outer[4]+r==Fraction(K,2)
    return (outer[1]*outer[2]+outer[4]*r)/(K*K)

if __name__=="__main__":
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument("index",type=int)
    cmd.add_argument("--core-deleted",type=int,choices=(0,1),default=0)
    cmd.add_argument("--pole-deleted",type=int,choices=(0,1),default=0)
    args=cmd.parse_args()
    result=exact_minimum(args.index,args.core_deleted,args.pole_deleted)
    result["explicit_upper"]=str(polynomial_upper(args.index,args.core_deleted,args.pole_deleted))
    print(json.dumps(result,indent=2))
