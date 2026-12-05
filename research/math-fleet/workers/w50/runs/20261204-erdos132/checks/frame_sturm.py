"""Isolate real roots of each frame polynomial and determine its determinant sign exactly."""
import argparse
import json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from anchor_heron_bezout import divrem, polynomial, scale


def value(p,x):
    r=Q(0)
    for c in reversed(p):
        r=r*x+c
    return r


def monic_abs(p):
    return scale(p,1/abs(p[-1])) if p else []


def sturm(p):
    if len(p)<2: return [p] if p else []
    d=[i*p[i] for i in range(1,len(p))]
    s=[monic_abs(p),monic_abs(d)]
    while s[-1]:
        _,rem=divrem(s[-2],s[-1])
        if not rem: break
        s.append(monic_abs(scale(rem,-1)))
    return s


def signs(seq,x):
    return [(v>0)-(v<0) for p in seq if (v:=value(p,x))]


def variations(seq,x):
    v=signs(seq,x)
    return sum(a!=b for a,b in zip(v,v[1:]))


def root_count(seq,a,b):
    if not seq: return 0
    return variations(seq,a)-variations(seq,b)


def bound(p):
    return 2+max((ceil(abs(c/p[-1])) for c in p[:-1]),default=0)


def intervals(F,H):
    sf,sh=sturm(F),sturm(H)
    if len(sf[-1])!=1: raise ValueError("repeated defining-polynomial root")
    cap=Q(max(bound(F),bound(H)))
    todo=[(-cap,cap)]; out=[]
    while todo:
        a,b=todo.pop(); nf=root_count(sf,a,b)
        if nf==0: continue
        nh=root_count(sh,a,b)
        if nf==1 and nh==0:
            m=(a+b)/2; v=value(H,m)
            if not v: raise ValueError("unexpected zero at sign witness")
            out.append(dict(low=str(a),high=str(b),F_variations=[variations(sf,a),variations(sf,b)],
                            H_variations=[variations(sh,a),variations(sh,b)],sign=1 if v>0 else -1))
            continue
        j=2
        while True:
            mid=a+(b-a)/j
            if value(F,mid) and value(H,mid): break
            j+=1
        todo += [(mid,b),(a,mid)]
    if len(out)!=root_count(sf,-cap,cap): raise ValueError("uncovered real roots")
    return out


def produce(source,dest):
    data=json.loads(source.read_text())
    frames=[]
    for row in data["frames"]:
        F,H=polynomial(row["F"]),polynomial(row["H"])
        found=intervals(F,H)
        frames.append(dict(degree=len(F)-1,intervals=found))
    by={}; rows=[]
    for n,p,o,k,mult in data["orbit_frames"]:
        frame=frames[k]; real=len(frame["intervals"])
        pos=sum(v["sign"]*(1 if int(mult)>0 else -1)>0 for v in frame["intervals"])
        record=dict(sites=n,pattern=p,orbit=o,frame=k,positive=pos,indefinite=real-pos,nonreal=frame["degree"]-real)
        rows.append(record)
        sums=by.setdefault(n,dict(orbits=0,degree=0,positive=0,indefinite=0,nonreal=0))
        sums["orbits"]+=1;sums["degree"]+=frame["degree"]
        for name in ("positive","indefinite","nonreal"):sums[name]+=record[name]
    report=dict(distinct_moduli=len({tuple(x["F"]) for x in data["frames"]}),distinct_primitive_frames=len(frames),
                by_sites=by,frame_intervals=frames,orbit_signatures=rows)
    dest.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(json.dumps(dict(distinct_moduli=report["distinct_moduli"],by_sites=by)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("frames",type=Path);p.add_argument("result",type=Path)
    args=p.parse_args();produce(args.frames,args.result)
