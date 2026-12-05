"""Project every candidate through a large finite bound in all square classes."""
from collections import defaultdict
from math import isqrt, prod
import argparse
import json
from pathlib import Path
import sys

parser=argparse.ArgumentParser()
parser.add_argument('helper_dir',type=Path)
parser.add_argument('digits',type=int)
parser.add_argument('inputs',type=Path,nargs='+')
args=parser.parse_args()
sys.path.insert(0,str(args.helper_dir.resolve()))
from w10_follow import search
marks=defaultdict(dict)
for f in args.inputs:
    for line in f.read_text().splitlines():
        v,x,y=map(int,line.split())
        marks[v][x]=y
for v in sorted(marks):
    abc=[1,4*v+4,(4*v+3)**2]
    for x in (v,4*v+1):
        n=prod(1+b*x for b in abc)
        y=isqrt(n)
        assert y*y==n
        marks[v][x]=y
    row=search(abc,10**args.digits,10**8)
    assert row['status']=='completed'
    actual=dict(row['marks'])
    assert all(actual.get(x)==y for x,y in marks[v].items())
    print(json.dumps({'v':v,**row}),flush=True)
