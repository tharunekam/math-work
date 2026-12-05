"""Complete fixed-c input sieve using the support of the odd exponents in x+1."""
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,json
from sympy import primerange

@lru_cache(maxsize=3)
def blocks(limit):
    ps=list(map(int,primerange(2,limit+1)))
    return [(ps[i:i+256],prod(ps[i:i+256])) for i in range(0,len(ps),256)]

def input_marks(task):
    b,c,anchors,limit=task
    support=(b-1)*(c-1)
    ds=[1]
    for ps,m in blocks(limit+1):
        g=gcd(m,support)
        if g==1: continue
        for p in ps:
            if g%p==0:
                ds.extend([d*p for d in ds if d*p<=limit+1])
                g//=p
                if g==1: break
    out={}
    probes=0
    for d in ds:
        for q in range(1,isqrt((limit+1)//d)+1):
            x=d*q*q-1
            if x<1: continue
            probes+=1
            # Removing the known square q^2 also limits the size of the square-root operand.
            v=d*(b*x+1)*(c*x+1)
            if v&15 not in (0,1,4,9): continue
            r=isqrt(v)
            if r*r==v:
                y=r*q
                assert y*y==(x+1)*(b*x+1)*(c*x+1)
                out[x]=y
    assert all(x in out for x in anchors)
    return dict(b=b,c=c,necessary_inputs=probes,marks=sorted(out.items()))

def models(path):
    m=defaultdict(set)
    for row in map(json.loads,path.read_text().splitlines()):
        for x,y,cs in row['pairs']:
            for c in cs:m[row['b'],c].update((x,y))
    return m

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('limit',type=int);p.add_argument('--workers',type=int,default=4);t=p.parse_args()
    m=models(t.input);blocks(t.limit+1)
    with ProcessPoolExecutor(max_workers=t.workers) as pool,t.output.open('w',buffering=1) as f:
        for row in pool.map(input_marks,[(b,c,list(v),t.limit) for (b,c),v in sorted(m.items())],chunksize=16):
            f.write(json.dumps(row,separators=(',',':'))+'\n')
            if len(row['marks'])>=6:print('SIX',row,flush=True)
    print(len(m),sha256(t.output.read_bytes()).hexdigest())
