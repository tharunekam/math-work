from concurrent.futures import ProcessPoolExecutor
from itertools import chain
from math import prod
from pathlib import Path
import json,sys
from w10_follow import search

def work(val):
    abc,known,k=val
    row=search(abc,10**k,100000)
    if row['status']=='completed':
        got=dict(row['marks'])
        assert all(x in got for x in known) and all(y*y==prod(1+a*x for a in abc) for x,y in got.items())
    return row

if __name__=='__main__':
    files=sys.argv[3:];seeds={}
    for f in files:
        for r in map(json.loads,open(f)):
            for abc,xs in r[6 if 'single' in f else 5]:seeds.setdefault(tuple(abc),set()).update(xs)
    with ProcessPoolExecutor(max_workers=2) as ex,open(sys.argv[1],'w',buffering=1) as dest:
        for r in ex.map(work,[(abc,xs,int(sys.argv[2])) for abc,xs in sorted(seeds.items())]):
            print(json.dumps(r,separators=(',',':')),file=dest)
            print(r['abc'],r['status'],len(r.get('marks',[])),flush=True)
