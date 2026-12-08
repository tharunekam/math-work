"""Extract and verify square-legged rectangles from the marked affine-square census."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from math import isqrt
from pathlib import Path
from asymmetric_campaign_registry import add
from known_affine_grids import registry

def square_root(x):
    x=F(x)
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)

def load_census():
    s=Path(__file__).resolve().parent
    u=s.parent/'square-units'
    paths=[s/'diagonal-prior-external.json',*[u/f'novel-diagonal-{t}.json' for t in ['1000-480','2500-480','1000-900','5000-360']],
           u/'asymmetric-60-240-seeds.json',u/'asymmetric-180-360-seeds.json',s/'extra-asym-complete.seeds.json',
           s/'extra-split-all.seeds.json',s/'extra-split-closure.seeds.json',s/'asym-closure/generation-001.seeds.json',
           s/'asymmetric-60-1200-prelim.seeds.json',*sorted((s/'core-expansion-merged').glob('*.seeds.json')),
           s/'fertile-full.seeds.json',s/'exotic-strong-ext-20000.seeds.json']
    r=registry();inputs={};charts=[]
    for p in paths:
        buf=p.read_bytes();inputs[p.name]=hashlib.sha256(buf).hexdigest()
        for i,row in enumerate(json.loads(buf)):add(r,row,dict(source=p.name,index=i))
    assert not r.witnesses
    return r,inputs

def main():
    s=Path(__file__).resolve().parent
    r,inputs=load_census();charts=[]
    for grid in r.grids:
        cols=[F(v*v) for v in grid['roots']];offs=sorted(grid['known'])
        if cols[0]+offs[0]!=0:continue
        cr=[square_root(c+offs[0]) for c in cols];rr=[square_root(t-offs[0]) for t in offs]
        assert len(cr)==5 and len(rr)==4 and cr[0]==rr[0]==0
        assert all(square_root(c*c+t*t)>=0 for c in cr for t in rr)
        charts.append(dict(id=grid['id'],five_legs=list(map(str,cr)),four_legs=list(map(str,rr)),origin=grid['origins'][0]))
    p=s/'zero-corner-charts.json';p.write_text(json.dumps(dict(census=len(r.grids),source_sha256=inputs,charts=charts),separators=(',',':'))+'\n')
    print(len(r.grids),len(charts),hashlib.sha256(p.read_bytes()).hexdigest())

if __name__=='__main__':main()
