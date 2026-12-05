"""Check 21-point left intervals against the target right bound of 19."""
import argparse
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json
import random
import sys
import time

from parity_duals import solve
from suffix_anchors import candidates, footprint, valid
from complete22 import inputs

def free(mask):
    return not any(mask & (mask>>d) & (mask>>(2*d)) & (mask>>(3*d)) for d in range(1,15))

def sample(words,size):
    rng=random.Random(1429021)
    selected={}
    while len(selected)<size//3:
        m=int(words[rng.randrange(len(words))])
        deleted=rng.choice([i for i in range(45) if m>>i&1])
        selected[m^(1<<deleted)]='deletion'
    order=list(range(45))
    while len(selected)<size:
        rng.shuffle(order)
        m=0
        for i in order:
            x=m|(1<<i)
            if free(x):
                m=x
                if m.bit_count()==21:
                    selected.setdefault(m,'random-greedy')
                    break
    return selected

def main(words,destination,size):
    cases=sample(inputs(words),size)
    stats=Counter()
    check=Counter()
    start=time.monotonic()
    with destination.open('wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as f:
        for i,(m,method) in enumerate(cases.items()):
            assert free(m) and m.bit_count()==21 and m<1<<45
            tree,visited=solve(m,False,40,25000)
            stats.update(visited)
            anchors=candidates(m,tree,19)
            f.write((json.dumps([m,method,anchors,tree],separators=(',',':'))+'\n').encode())
            if i%128==127:print(i+1,dict(stats),flush=True)
    with gzip.open(destination,'rt') as f:
        seen=set()
        for line in f:
            m,method,anchors,tree=json.loads(line)
            assert m not in seen and cases[m]==method and free(m) and m.bit_count()==21
            seen.add(m)
            conditions=footprint(tree,19)
            assert anchors and all(a&m==a and valid(a,conditions) for a in anchors)
            check['anchors']+=len(anchors)
            check['leaves']+=len(conditions)
            check[method]+=1
        assert seen==set(cases)
    report=dict(left_population=21,right_bound=19,sampled=len(cases),search=stats,independent=check,
                seconds=time.monotonic()-start,bytes=destination.stat().st_size,
                sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),formal_replay='pending')
    destination.with_suffix('').with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('catalogue',type=Path)
    p.add_argument('destination',type=Path)
    p.add_argument('--size',type=int,default=384)
    a=p.parse_args()
    main(a.catalogue,a.destination,a.size)
