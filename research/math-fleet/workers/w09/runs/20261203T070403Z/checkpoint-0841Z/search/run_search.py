#!/usr/bin/env python3
"""Reproducible exact coefficient search, emphasizing four or more levels."""
import argparse
import json
import random
import time
from pathlib import Path
from exact_coefficients import evaluate


def positive_composition(total, parts, rng):
    cuts=[0]+sorted(rng.sample(range(1,total),parts-1))+[total]
    return tuple(cuts[i+1]-cuts[i] for i in range(parts))


def rhs_weighted_profile(levels,rng):
    """Sample a monomial exactly according to R evaluated at all active y=1."""
    n=sum(levels);k=2*n-2
    g=1
    for j,t in enumerate(levels):g*=(j+1)**(2*t)
    selected=[]
    for j,t in enumerate(levels):
        first=(j+1)**k
        second=g//((j+1)**2)
        selected.append(sum(rng.randrange(first+second)<first for _ in range(t)))
    if sum(selected)==n:selected=[0]*len(levels)
    base=2*(n-1-sum(selected))
    m=[0]*len(levels)
    for j,(t,s) in enumerate(zip(levels,selected)):
        for _ in range(base*t+2*n*s):m[rng.randrange(j+1)]+=1
    return tuple(m)


parser=argparse.ArgumentParser()
parser.add_argument('--dimensions',type=int,nargs='+',required=True)
parser.add_argument('--samples',type=int,default=100)
parser.add_argument('--seed',type=int,default=121687)
parser.add_argument('--output',required=True)
args=parser.parse_args()
rng=random.Random(args.seed)
path=Path(args.output)
summary=[]
with path.open('w') as output:
    for n in args.dimensions:
        start=time.monotonic();counts={-1:0,0:0,1:0}
        for i in range(args.samples):
            q=n if i%4==0 else rng.randrange(4,min(n,8)+1)
            levels=(1,)*n if q==n else positive_composition(n,q,rng)
            degree=2*n*(n-1)
            mode=i%3
            if mode==0:
                m=positive_composition(degree,q,rng)
            elif mode==1:
                m=rhs_weighted_profile(levels,rng)
            else:
                tail=rng.randrange(q-1,min(degree,5*q+20))
                m=(degree-tail,)+positive_composition(tail,q-1,rng)
            result=evaluate(levels,m)
            result.update(sample=i,mode=mode,seed=args.seed)
            output.write(json.dumps(result)+'\n')
            output.flush()
            counts[result['sign']]+=1
            if result['sign']<0:
                print(json.dumps({'COUNTEREXAMPLE':result}),flush=True)
                raise SystemExit(10)
        item={'n':n,'samples':args.samples,'sign_counts':counts,
              'elapsed_seconds':round(time.monotonic()-start,3)}
        summary.append(item)
        path.with_suffix('.summary.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(json.dumps(item),flush=True)
