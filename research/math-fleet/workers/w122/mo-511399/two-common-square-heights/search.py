"""Exhaust the stated positive input box for every normalized three-coefficient choice."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import gcd,isqrt,prod
from pathlib import Path

primes=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71)

@lru_cache(maxsize=None)
def masks(p,mod,limit):
    """Periodic bitsets for nonresidue/zero at x in [1,limit], bit x-1."""
    qr={y*y%p for y in range(1,p)}
    bad=zero=0
    for j in range(p):
        y=(1+mod*(j+1))%p
        if not y:zero|=1<<j
        elif y not in qr:bad|=1<<j
    repeat=((1<<(p*((limit+p-1)//p)))-1)//((1<<p)-1)
    bitcap=(1<<limit)-1
    return (bad*repeat)&bitcap,(zero*repeat)&bitcap

def scan(job):
    u,v,coeff,limit=job
    allbits=(1<<limit)-1
    extra=[]
    tested=sqchecks=0
    for a,b,c in combinations(coeff,3):
        g=gcd(a,gcd(b,c))
        aa,bb,cc=a//g,b//g,c//g
        known=(g*u,g*v)
        bits=allbits
        for k in known:
            if k<=limit:bits^=1<<(k-1)
        tested+=1
        for p in primes:
            neg1,zero1=masks(p,aa%p,limit)
            neg2,zero2=masks(p,bb%p,limit)
            neg3,zero3=masks(p,cc%p,limit)
            bits&=~((neg1^neg2^neg3)&~(zero1|zero2|zero3))
            if not bits:break
        marks={}
        while bits:
            q=bits&-bits;x=q.bit_length();bits^=q;sqchecks+=1
            val=(1+aa*x)*(1+bb*x)*(1+cc*x)
            y=isqrt(val)
            if y*y==val:marks[x]=y
        if marks:
            for x in known:
                val=(1+aa*x)*(1+bb*x)*(1+cc*x);y=isqrt(val);assert val==y*y
                marks[x]=y
            extra.append([[aa,bb,cc], sorted(marks.items())])
            if len(marks)>=6:print('SIX',aa,bb,cc,marks,flush=True)
    return {'fixed_heights':[u,v],'triples_tested':tested,'additional_root_checks':sqchecks,'more':extra}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('max_input',type=int)
    ap.add_argument('out',type=Path);ap.add_argument('--workers',type=int,default=2)
    a=ap.parse_args()
    rows=[json.loads(l) for l in gzip.open(a.source,'rt')]
    totals=Counter();hit={}
    with ProcessPoolExecutor(max_workers=a.workers) as pool,gzip.open(a.out,'wt') as f:
        for r in pool.map(scan,((u,v,c,a.max_input) for u,v,c in rows),chunksize=2):
            f.write(json.dumps(r,separators=(',',':'))+'\n')
            for slopes,xys in r['more']:
                m=hit.setdefault(tuple(slopes),{})
                m.update(xys)
                if len(m)>=6:print('SIX MERGED',slopes,m,flush=True)
            totals.update({k:r[k] for k in ('triples_tested','additional_root_checks')})
    print('totals',dict(totals),'distinct extras',len(hit),'hist',dict(Counter(map(len,hit.values()))))
