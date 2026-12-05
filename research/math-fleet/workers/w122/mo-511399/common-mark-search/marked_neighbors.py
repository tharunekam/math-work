from collections import defaultdict
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import json
from pell_fibers import factors,records

def sf(x):return prod(p for p,k in factors(x).items()if k%2)
def run(source_file, max_digits, output):
    source=json.loads(Path(source_file).read_text())
    candidates=defaultdict(set);norms=0;fibers=0;witnesses=0
    for r in source:
        abc=list(map(int,r['abc']));marks=list(map(int,r['marks']))
        for ai,old in enumerate(abc):
            a,b=[h for i,h in enumerate(abc) if i!=ai]
            use=marks
            classes={v:sf(min(1+old*v,(1+a*v)*(1+b*v))) for v in use}
            for u,v in combinations(use,2):
                d1,d2=classes[u],classes[v];D=d1*d2*u*v;k=v-u
                found=set();fibers+=1
                for U,V in records(D,k,factors(k),2*u*v*10**max_digits+u+v):
                    norms+=1;c,rem=divmod(U-u-v,2*u*v)
                    if rem or c in (a,b) or c<=0:continue
                    w1,g1=divmod(1+c*u,d1);w2,g2=divmod(1+c*v,d2)
                    if g1 or g2 or isqrt(w1)**2!=w1 or isqrt(w2)**2!=w2:continue
                    found.add(c)
                assert old in found
                witnesses+=len(found)
                for c in found:
                    div=gcd(gcd(a,b),c);model=tuple(sorted([a//div,b//div,c//div]))
                    candidates[model].update(div*x for x in marks if isqrt(prod(1+x*z for z in (a,b,c)))**2==prod(1+x*z for z in (a,b,c)))
    print('source',len(source),'fibers',fibers,'norms',norms,'pair_hits',witnesses,'models',len(candidates),flush=True)
    with open(output,'w')as f:
        for abc,xs in sorted(candidates.items()):print(json.dumps(dict(abc=list(map(str,abc)),marks=list(map(str,sorted(xs)))),separators=(',',':')),file=f)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('source_file')
    p.add_argument('max_digits',type=int)
    p.add_argument('output')
    args=p.parse_args()
    run(args.source_file,args.max_digits,args.output)
