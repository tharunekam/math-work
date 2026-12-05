"""Exact modular preselection of twists with a positive mark, followed by integer sqrt."""
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import argparse
import json
from search import models, root_configs


def sieve(max_x):
    moduli=(64,9,5,7,11,13,17,19,23,29,31,37,41,43,47)
    tables={}
    for m in moduli:
        squares={v*v%m for v in range(m)}
        copies=((1<<(m*(1+max_x//m)))-1)//((1<<m)-1)
        tables[m]=(squares,copies)
    @lru_cache(maxsize=30000)
    def period(m,a,b,c):
        squares,copies=tables[m]
        mask=sum(1<<x for x in range(m) if ((1+a*x)*(1+b*x)*(1+c*x))%m in squares)
        return mask*copies
    def marks(abc):
        valid=(1<<(max_x+1))-2
        for m in moduli:
            valid &= period(m,*sorted(a%m for a in abc))
            if not valid: break
        out=[]
        while valid:
            bit=valid&-valid
            x=bit.bit_length()-1
            f=prod(1+a*x for a in abc)
            if isqrt(f)**2==f:out.append(x)
            valid-=bit
        return out
    return marks


def main():
    p=argparse.ArgumentParser()
    p.add_argument('lower',type=int);p.add_argument('upper',type=int)
    p.add_argument('X',type=int);p.add_argument('output',type=Path)
    args=p.parse_args(); tally=Counter(); by_ratio={}
    marks=sieve(args.X)
    with args.output.open('w') as stream:
        for r in sorted(root_configs()):
            part=Counter()
            for abc,O in models(*r.as_integer_ratio(),args.upper):
                if abc[0]<args.lower:continue
                xs=marks(abc);part[len(xs)]+=1
                if xs: print(*abc,*xs,file=stream,flush=True)
            tally.update(part);by_ratio[str(r)]=dict(part)
    print(json.dumps(dict(minimum_slope=[args.lower,args.upper],input_bound=args.X,model_counts=tally,by_ratio=by_ratio),indent=2))

if __name__=='__main__':main()
