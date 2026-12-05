"""Primitive harmonic slope triples, with direct and Pell tests at every enumerated model."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'signature/prerequisites'))
from follow import search

def triples(cap):
    for u in range(1, isqrt(2*cap)+1):
        for v in range(u+1, 2*cap//u-u+1):
            if gcd(u,v) != 1:
                continue
            g=gcd(u+v,2)
            a,b,c=u*(u+v)//g,2*u*v//g,v*(u+v)//g
            if a <= cap:
                assert 0<a<b<c and gcd(gcd(a,b),c)==1 and b*(a+c)==2*a*c
                yield u,v,(a,b,c)

def main():
    parser=ArgumentParser()
    parser.add_argument('cap',type=int)
    parser.add_argument('exponent',type=int)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    assert args.cap>0 and args.exponent>0
    bound=10**args.exponent
    tally=Counter()
    maximum=0
    with gzip.open(args.out,'wt',compresslevel=6) as stream:
        for u,v,abc in triples(args.cap):
            row=search(abc,bound,10**12)
            assert row['status']=='completed'
            assert all(0<x<=bound and y>0 and y*y==prod(1+a*x for a in abc) for x,y in row['marks'])
            n=len(row['marks'])
            if n>maximum:
                print('new maximum',abc,n,row['marks'],flush=True)
                maximum=n
            tally[n]+=1
            row.update(u=u,v=v)
            stream.write(json.dumps(row,separators=(',',':'))+'\n')
    print(json.dumps(dict(models=sum(tally.values()),mark_histogram=tally,
                          archive_sha256=sha256(args.out.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':
    main()
