"""Find small rational affine certificates on the two erasure families for ordinary Lean replay."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
from verify import domain
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'affine'))
from parity_duals import solve
from suffix_anchors import footprint,valid

BLOCK=64

def verify(path, expected, population):
    counts=Counter()
    seen=[]
    with gzip.open(path,'rt') as stream:
        for line in stream:
            mask,tree=json.loads(line)
            tests=footprint(tree,40-population)
            assert valid(mask,tests)
            counts['leaves']+=len(tests)
            counts['nodes']+=2*len(tests)-1
            seen.append(mask)
    assert seen==expected
    return counts

def build(words,population,index,dest):
    path=dest/f'compact-{population}-{index:03}.jsonl.gz'
    if path.is_file():
        return verify(path,words,population)
    temp=path.with_suffix('.part')
    with temp.open('wb') as raw,gzip.GzipFile(fileobj=raw,filename='',mode='wb',mtime=0) as out:
        for m in words:
            tree,_=solve(m,False,40,25000)
            assert valid(m,footprint(tree,40-population))
            out.write((json.dumps([m,tree],separators=(',',':'))+'\n').encode())
    counts=verify(temp,words,population)
    temp.replace(path)
    return counts

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('dest',type=Path)
    p.add_argument('--index',type=int,default=0)
    p.add_argument('--lanes',type=int,default=1)
    p.add_argument('--population',type=int,nargs='+',default=[21,22])
    a=p.parse_args()
    assert 0<=a.index<a.lanes
    a.dest.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    receipt={}
    for k in a.population:
        words=domain(k)
        counts=Counter()
        for block,pos in enumerate(range(0,len(words),BLOCK)):
            if block%a.lanes!=a.index:continue
            local=words[pos:pos+BLOCK]
            counts.update(build(local,k,block,a.dest))
            counts['profiles']+=len(local)
            if block%8==0:print(k,block,dict(counts),flush=True)
        receipt[str(k)]=dict(counts)
    print('seconds',round(time.monotonic()-start,3),'counts',receipt,flush=True)
