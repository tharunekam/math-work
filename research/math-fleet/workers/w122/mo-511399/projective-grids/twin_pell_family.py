"""Generate the two marked square completions and scan every bounded positive input."""
import argparse
import json
import subprocess
from collections import Counter
from math import isqrt
from pathlib import Path
base=Path(__file__).resolve().parent
def models(tmax, exponent, box):
    rows={}
    def keep(t,a,b,c):
        if a<=0 or len({a,b,c})<3:
            return
        triple=tuple(sorted((a,b,c)))
        m=t-1
        s=2*t*(2*t-1)*(4*t-3)
        inputs=(m,s-1)
        for x in inputs:
            z=(1+a*x)*(1+b*x)*(1+c*x)
            assert isqrt(z)**2==z
        rows.setdefault(triple,set()).update(inputs)
    for t in range(2,tmax+1):
        L=2*t*(2*t-1)*(4*t-3);d=L//t;q=8*t-5;H=4*L-1
        for e in (-1,1):
            v,u=1,1
            for k in range(1,exponent+1):
                v,u=q*v+e*2*d*u,e*2*v+q*u
                assert v*v-d*u*u==1-d
                if (u*u-1)%(t-1):
                    continue
                a=(u*u-1)//(t-1);b=L*a+1
                for c in (1,H*H):
                    keep(t,a,b,c)
    for r in map(json.loads,box.open()):
        for z in r['pairs']:
            for c in z['completions']:
                keep(r['t'],z['a'],z['b'],c)
    return rows
def scan(rows,height):
    child=subprocess.Popen([str(base.parent/'shape-sieve'),str(height)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    src=''.join(' '.join(map(str,t))+'\n' for t in rows)
    out,log=child.communicate(src)
    if child.returncode:raise RuntimeError(log)
    hits={}
    for triple,_,marks in map(json.loads,out.splitlines()):
        hits[tuple(triple)]={x for x,_ in marks}
    return hits
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tmax',type=int);p.add_argument('exponent',type=int);p.add_argument('height',type=int);p.add_argument('box',type=Path);p.add_argument('dest',type=Path)
    a=p.parse_args();rows=models(a.tmax,a.exponent,a.box);hits=scan(rows,a.height)
    summary=Counter()
    with a.dest.open('w') as out:
        for triple,seeds in rows.items():
            assert {x for x in seeds if x<=a.height}<=hits.get(triple,set())
            marks=hits.get(triple,set())|seeds
            summary[len(marks)]+=1
            news=sorted(marks-seeds)
            if news:print(json.dumps(dict(triple=triple,seeds=sorted(seeds),other=news)),file=out)
    print(json.dumps(dict(models=len(rows),height=a.height,tmax=a.tmax,exponent=a.exponent,found_counts=dict(summary))),flush=True)
