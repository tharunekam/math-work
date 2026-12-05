"""Generate new curves by transposing triples of known marked inputs."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess


def validate(abc, heights):
    return {x for x in heights if (y:=prod(1+s*x for s in abc))==isqrt(y)**2}


def research(catalog,scanner,cutoff,rounds):
    entry=json.loads(Path(catalog).read_text())
    known={tuple(map(int,row["coefficients"])):{int(x) for x,y in row["marks"]}
           for row in entry["models"]}
    for curve,xs in known.items():
        assert validate(curve,xs)==xs
    frontier=dict(known)
    receipts=[]
    visited=set(known)
    for generation in range(1,rounds+1):
        next_input=defaultdict(set)
        transposed=Counter()
        for coeffs,points in frontier.items():
            for chosen in combinations(sorted(points),3):
                rows=validate(chosen,coeffs)
                transposed[len(rows)]+=1
                g=gcd(*chosen)
                target=tuple(t//g for t in chosen)
                next_input[target].update(g*t for t in rows)
        pending={curve:xs for curve,xs in next_input.items() if curve not in visited}
        if not pending:
            break
        for (a,b,c),xs in pending.items():
            h,rem=divmod(c-a-b,a*b)
            if h>0 and not rem:
                xs.add(h)
        lines=''.join(' '.join(map(str,[*abc,len(xs),*sorted(xs)]))+'\n' for abc,xs in pending.items())
        run=subprocess.run([scanner,str(cutoff)],input=lines,text=True,capture_output=True,check=True)
        result={}
        for line in run.stdout.splitlines():
            abc,xs=json.loads(line)
            curve=tuple(abc);xs=set(xs)
            assert pending[curve]<=xs and validate(curve,xs)==xs
            result[curve]=xs
        assert len(result)==len(pending)
        receipts.append(dict(generation=generation,parents=len(frontier),choices=sum(transposed.values()),
            row_counts=dict(transposed),unique=len(next_input),fresh=len(pending),
            histogram=dict(Counter(map(len,result.values()))),scanner=run.stderr.strip(),
            figures=[[*key,sorted(xs)] for key,xs in result.items() if len(xs)>=3]))
        visited.update(result)
        frontier={abc:xs for abc,xs in result.items() if len(xs)>=3}
        if not frontier:break
    return receipts


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('catalog')
    p.add_argument('scanner')
    p.add_argument('--bound',type=int,default=262144)
    p.add_argument('--rounds',type=int,default=8)
    args=p.parse_args()
    print(json.dumps(research(args.catalog,args.scanner,args.bound,args.rounds),separators=(',',':')))
