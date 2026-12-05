"""Exact bounded Pell projections; carry forward identified prior complete rows."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json,gzip,sys,argparse
from transposition import D,base,paths
sys.path.insert(0,str(base/'signature/prerequisites'))
import follow
from sympy import factorint,isprime
BOUND=10**100
explicit=[('regular/pell.jsonl.gz',0),('inverse/large-pell.jsonl.gz',0),('literature/branch-replacement/transposed-through-1e150.jsonl',150),('projective/extended-1e120.jsonl',0),('published-j-origins/pell.jsonl.gz',100),('published-j-origins/exceptional-pell.jsonl.gz',100),('published-j-origins/shared-class-pell.jsonl.gz',100),('fixed-j-origin/low32.jsonl.gz',100),('fixed-j-origin/mid128.jsonl.gz',100),('fixed-j-origin/mid512.jsonl.gz',100),('fixed-j-origin/high-anchored.jsonl.gz',120)]

def prior_rows(wanted):
    prior={}
    def accept(abc,marks,name,ceiling):
        if abc not in wanted or ceiling<BOUND:return
        hits=[]
        for p in marks:
            t=int(p[0] if isinstance(p,(list,tuple)) else p)
            if t>BOUND:continue
            z=prod(1+t*a for a in abc);y=isqrt(z);assert y*y==z
            hits.append([t,y])
        if abc in prior:assert hits==prior[abc]['marks']
        else:prior[abc]=dict(abc=abc,status='inherited',source=name,bound=str(BOUND),marks=hits)
    for name,power in [(p,0) for p in paths if p.endswith('projection.jsonl') or p.endswith('pell.jsonl') or p.endswith('pell-100.jsonl') or p.endswith('table.json')]+explicit:
        p=base/name
        if not p.exists():continue
        lines=(gzip.decompress(p.read_bytes()) if name.endswith('.gz') else p.read_bytes())
        rows=json.loads(lines) if name.endswith('table.json') else map(json.loads,lines.splitlines())
        for z in rows:
            a=z.get('abc') or z.get('A')
            if a is None or not (z.get('status') in ['completed','inherited'] or 'projection'in z):continue
            accept(tuple(map(int,a)),z['marks'],name,int(z.get('bound',10**power)))
    return prior

@lru_cache(maxsize=4096)
def prime_proven(p):
    if p<2**64:return isprime(p)
    if not isprime(p):return False
    f=factor_one(p-1)
    for q in f:
        for a in range(2,256):
            if pow(a,p-1,p)==1 and __import__('math').gcd(pow(a,(p-1)//q,p)-1,p)==1:break
        else:return False
    return True

@lru_cache(maxsize=16384)
def factor_one(n):
    f={int(p):int(e) for p,e in factorint(n).items()}
    if prod(p**e for p,e in f.items())!=n or not all(prime_proven(p) for p in f):raise ArithmeticError('factor proof incomplete')
    return f

def project(w):
    abc,limit=w
    if max(abc).bit_length()>85:return dict(abc=abc,status='coefficient_budget')
    a,b,c=abc;ds=[b-a,c-a,c-b]
    fs={v:factor_one(v) for v in [*abc,*ds]}
    for i,j in [(0,1),(0,2),(1,2)]: fs[ds[i]*ds[j]]=dict(Counter(fs[ds[i]])+Counter(fs[ds[j]]))
    old=follow.factors
    try:
        follow.factors=fs.__getitem__
        r=follow.search(abc,BOUND,limit)
    finally:follow.factors=old
    for t,y in r.get('marks',[]):assert prod(1+a*t for a in abc)==y*y
    return r

def run(inputfile,outputfile,limit,workers):
    rows=[json.loads(l) for l in inputfile.read_text().splitlines()]
    priors=prior_rows({tuple(r['abc']) for r in rows})
    prev={}
    if outputfile.exists():
        for l in outputfile.read_text().splitlines():
            r=json.loads(l);k=tuple(r['abc'])
            if k in prev:raise ValueError('duplicate existing row')
            prev[k]=r
    rows.sort(key=lambda r:(-len(r['inherited']),max(r['abc']).bit_length(),r['abc']))
    wanted={tuple(r['abc']):r for r in rows}
    def write(f,r):
        abc=tuple(r['abc'])
        if r['status'] in ['inherited','completed']:
            obtained={p[0] for p in r['marks']}
            assert {x for x in wanted[abc]['inherited'] if x<=BOUND}<=obtained
        f.write(json.dumps(r,separators=(',',':'))+'\n');f.flush()
        if len(r.get('marks',[]))>=5:
            print(len(r['marks']),r['abc'],r['marks'],r['status'],flush=True)
    with outputfile.open('a') as f:
        for a,r in priors.items():
            if a not in prev:write(f,r)
        pending=[(a,limit) for a in wanted if a not in prev and a not in priors]
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for r in pool.map(project,pending,chunksize=1):write(f,r)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('input');ap.add_argument('output');ap.add_argument('--streams',type=int,default=6000);ap.add_argument('--workers',type=int,default=3);args=ap.parse_args()
    run(Path(args.input),Path(args.output),args.streams,args.workers)
