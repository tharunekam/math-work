"""Recover every integral residual intersection for signed interpolation on four to six known points."""
from flint import fmpz_poly
from itertools import combinations,product
from math import gcd,lcm,prod,isqrt
from collections import Counter
import json,gzip,sys
from pathlib import Path
root=Path(__file__).resolve().parent
def intersections(A,marks):
    values=sorted([(0,1),*marks])
    entries={x:y for x,y in values};additions={};counts=Counter()
    curve=fmpz_poly([1])
    for a in A:curve*=fmpz_poly([1,a])
    for size in range(4,min(6,len(values))+1):
        for selected in combinations(values,size):
            xs=[p for p,_ in selected];Z=fmpz_poly([1]);base=[fmpz_poly([-h,1]) for h in xs]
            for v in base:Z*=v
            denominators=[prod(h-u for u in xs if h!=u) for h in xs];den=lcm(*map(abs,denominators))
            pieces=[(Z//v)*(y*(den//d)) for (_,y),v,d in zip(selected,base,denominators,strict=True)]
            for ss in product((-1,1),repeat=size-1):
                q=pieces[0]
                for sg,p in zip(ss,pieces[1:]):q+=sg*p
                rhs=q*q-den*den*curve;h,rem=divmod(rhs,Z);assert rem==0 and h
                counts[str(size)]+=1
                for n,m in h.roots():
                    x=int(n)
                    if x<=0 or x in entries:continue
                    w=prod(1+a*x for a in A);y=isqrt(w);assert y*y==w and abs(q(x))==den*y
                    additions[x]=[x,y,size,xs,[1,*ss]]
    return counts,sorted(additions.values())
def run():
    source=root.parent/'linear-product-sections';models={}
    with gzip.open(source/'split-all.jsonl.gz','rt') as f:
        for l in f:
            A,ms,meta=json.loads(l);models[tuple(A)]={x:y for x,y in ms}
    with gzip.open(source/'split-group2.jsonl.gz','rt') as f:
        for l in f:
            z=json.loads(l);ms=models[tuple(z['abc'])]
            for x,y,*_ in z['extra']:ms[x]=y
    z=json.loads((root.parent/'sadowski-surface'/'fourteen-higher-summary.json').read_bytes())
    for row in z:
        t=row['t'];A=(1,12*t+7,12*t*t+19*t+8);models.setdefault(A,{}).update(dict(row['marks']))
    found=[];counts=Counter();hist=Counter();n=0
    for A,points in models.items():
        assert all(y*y==prod(1+a*x for a in A) for x,y in points.items());qs,rows=intersections(A,points.items());counts.update(qs);hist[len(points)]+=1;n+=1
        if rows:found.append([A,sorted(points.items()),rows])
        if n%500==0:print('CURVES',n,'extras',len(found),flush=True)
    out=dict(curves=n,starting_marks=hist,counts=counts,extra=found)
    (root/'signed-intersections-census.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('COMPLETE',n,hist,counts,[(a,len(z),len(rs)) for a,z,rs in found],flush=True)
if __name__=='__main__':run()
