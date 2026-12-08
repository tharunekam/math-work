"""Merge the two verified sources of extra points on the same triple quotient."""
from fractions import Fraction as F
from itertools import combinations
import argparse
import json
from pathlib import Path

from extra_generators import chart_inputs

TRIPLES=list(combinations(range(5),3))

def read_charts(path):
    output={}
    lines=iter(path.read_text().splitlines())
    for line in lines:
        ident,delta,third,left,right,count=line.split()
        points=[tuple(map(F,next(lines).split())) for _ in range(int(count))]
        output[int(ident)]=([delta,third,left,right],points[:4],set(points[4:]))
    return output

def merge(seeds_file,folder):
    seeds=json.loads(seeds_file.read_bytes())
    half=read_charts(folder/"half-generators.in")
    original=chart_inputs(seeds)
    lines=iter((folder/"generators.in").read_text().splitlines())
    for row in lines:
        vals=list(map(int,row.split()))
        original_id,_,_,den,*_=vals
        seed,low,gap,extra,_,_=original[original_id]
        cols=sorted(map(F,seeds[seed][2]["original_five_labels"]))
        ids=tuple(sorted((cols.index(low),cols.index(low+gap),cols.index(low+extra))))
        chart=10*seed+TRIPLES.index(ids)
        _,old,points=half[chart]
        for k in range(vals[-1]):
            n,q,j,v=map(int,next(lines).split())
            pt=(F(n*n,q*q)-low+cols[ids[0]],F(n*j*v,q*q*q*den))
            if k<4: assert pt in old
            else: points.add(pt)
    output=[]
    for ident,(labels,old,points) in sorted(half.items()):
        assert not set(old)&points
        pts=old+sorted(points)
        output.append(" ".join([str(ident),*labels,str(len(pts))]))
        output.extend(f"{x} {y}" for x,y in pts)
    dest=folder/"all-generators.in"
    dest.write_text("\n".join(output)+"\n")
    print(len(half),sum(len(v[2]) for v in half.values()))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds",type=Path);ap.add_argument("folder",type=Path)
    opts=ap.parse_args();merge(opts.seeds,opts.folder)
