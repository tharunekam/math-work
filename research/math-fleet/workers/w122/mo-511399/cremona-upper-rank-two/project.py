"""Validate every recovered seed and search its product square condition to the named bound."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys
import time

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'deps'))
from local_fibers import search

def model_marks():
    hit={}
    for file in sorted(here.glob('r*-n*-allgens.*.jsonl.gz')):
        with gzip.open(file,'rt') as f:
            for line in f:
                for abc,marks in json.loads(line)['models']:
                    a,b,c=abc
                    assert 0<a<b<c and gcd(a,b,c)==1
                    out=hit.setdefault((a,b,c),{})
                    for x,y in marks:
                        assert x>0 and y>0 and y*y==(a*x+1)*(b*x+1)*(c*x+1)
                        assert out.setdefault(x,y)==y
    return hit

def project(job):
    abc,power,budget=job
    return search(abc,10**power,budget)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--power',type=int,default=300)
    ap.add_argument('--budget',type=int,default=50000)
    ap.add_argument('--workers',type=int,default=2)
    opts=ap.parse_args()
    ledger=here/f'projections-{opts.power}.jsonl'
    seen=set()
    if ledger.exists():
        seen={tuple(json.loads(l)['abc']) for l in ledger.read_text().splitlines()}
    with ProcessPoolExecutor(max_workers=opts.workers) as pool, ledger.open('a',buffering=1) as f:
        while True:
            hit=model_marks()
            jobs=sorted(hit.keys()-seen,key=lambda abc:(-len(hit[abc]),abc))
            for row in pool.map(project,((abc,opts.power,opts.budget) for abc in jobs),chunksize=1):
                abc=tuple(row['abc'])
                if row['status']=='completed':
                    known=dict(row['marks'])
                    assert all(known[x]==y for x,y in hit[abc].items() if x<=10**opts.power)
                    if len(known)>=5:print('HIT',abc,len(known),known,flush=True)
                f.write(json.dumps(row,separators=(',',':'))+'\n')
                seen.add(abc)
            print('projection done through',len(seen),'models',flush=True)
            if len(list(here.glob('r5-n2-allgens.*.jsonl.gz')))==40 and len(list(here.glob('r2-n1-allgens.*.jsonl.gz')))==40 and model_marks().keys()==seen:break
            time.sleep(8)
