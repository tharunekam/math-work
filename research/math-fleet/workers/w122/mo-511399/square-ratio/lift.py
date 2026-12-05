"""For each available pair of two-factor marks, enumerate normalized coefficient triples."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json

from sympy import divisors, sqrt_mod

def extend(p,q,anchors,limit,models,counts):
    for r,s in combinations(anchors,2):
        for scale in map(int,divisors(gcd(r,s))):
            u,v=r//scale,s//scale
            cap=isqrt(1+limit*u)
            roots=[0] if u==1 else sorted(map(int,sqrt_mod(1,u,all_roots=True)))
            counts['anchor_normalizations']+=1
            for root in roots:
                begin = root if root>=2 else root+((2-root+u-1)//u)*u
                for A in range(begin,cap+1,u):
                    c=(A*A-1)//u
                    if c in (scale*p*p,scale*q*q) or gcd(c,scale)>1:
                        continue
                    value=1+c*v
                    B=isqrt(value)
                    if B*B!=value:
                        continue
                    original=sorted((scale*p*p,scale*q*q,c))
                    models[tuple(original)].update((u,v))
                    counts['curve_occurrences']+=1

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('limit',type=int)
    ap.add_argument('pairs',type=Path,nargs='+')
    args=ap.parse_args()
    models=defaultdict(set)
    counts=Counter()
    reads={}
    for fname in args.pairs:
        for line in fname.read_text().splitlines():
            p,q,*xs=map(int,line.split())
            if (p,q) in reads: assert reads[p,q]==xs
            reads[p,q]=xs
    for (p,q),xs in sorted(reads.items()):
        extend(p,q,xs,args.limit,models,counts)
    for curve,marks in sorted(models.items()):
        for x in marks:
            a,b,c=curve
            value=(a*x+1)*(b*x+1)*(c*x+1)
            assert isqrt(value)**2==value
        print(json.dumps([curve,sorted(marks)],separators=(',',':')))
    counts['multi_mark_square_pairs']=len(reads)
    counts['distinct_primitive_curves']=len(models)
    counts['third_coefficient_maximum']=args.limit
    import sys
    print(json.dumps(counts,sort_keys=True),file=sys.stderr)
if __name__=='__main__':main()
