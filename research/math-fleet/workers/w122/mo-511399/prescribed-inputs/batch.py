import argparse
import itertools
import json
from collections import defaultdict
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess

def launch(bound,xs):
    row=subprocess.run(['./peel',str(bound),*map(str,xs)],capture_output=True,text=True,check=True)
    data=[tuple(map(int,line.split())) for line in row.stdout.splitlines()]
    assert len(data)==len(set(data))
    for abc in data:
        assert list(abc)==sorted(set(abc))
        assert all((lambda z:isqrt(z)**2==z)(prod(a*x+1 for a in abc)) for x in xs)
    return data,row.stderr.strip()

def audit():
    for xs in [(1,8),(4,8,17),(2,3),(3,7,13),(1,2,3)]:
        B=75
        found,_=launch(B,xs)
        expect={abc for abc in itertools.combinations(range(1,B+1),3) if all((lambda z:isqrt(z)**2==z)(prod(a*x+1 for a in abc)) for x in xs)}
        assert expect==set(found)
    found,_=launch(300,(4,8,17))
    assert (1,55,276) in found
    print('Five independent exhaustive tests at B=75 and the (1,55,276) positive control passed.')

def batch(B,top,stem):
    models=defaultdict(set);logs=[]
    for u,v in itertools.combinations(range(1,top+1),2):
        rows,log=launch(B,(u,v))
        logs.append([u,v,log])
        for abc in rows:
            g=gcd(*abc)
            reduced=tuple(a//g for a in abc)
            models[reduced].update((g*u,g*v))
    out=Path(stem)
    out.with_suffix('.jsonl').write_text(''.join(json.dumps([abc,sorted(xs)],separators=(',',':'))+'\n' for abc,xs in sorted(models.items())))
    out.with_suffix('.log').write_text(json.dumps({'bound':B,'maximum_prescribed_input':top,'normalized_curves':len(models),'runs':logs},indent=1)+'\n')

if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('--audit',action='store_true');args.add_argument('--bound',type=int,default=180000);args.add_argument('--top',type=int,default=10);args.add_argument('--output',default='batch')
    a=args.parse_args()
    if a.audit:audit()
    else:batch(a.bound,a.top,a.output)
