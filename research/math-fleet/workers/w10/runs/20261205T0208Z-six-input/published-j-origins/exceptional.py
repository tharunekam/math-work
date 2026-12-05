"""Project all pairwise-coprime models and every singly shared model with a small mark."""
from pathlib import Path
from math import prod,isqrt
from collections import Counter
import gzip,json
from origins import HERE,BASE,previous
from follow import search


def run():
    known=previous()
    for file,bd in ((HERE/'pell.jsonl.gz',10**100),(BASE/'fixed-j-origin/low32.jsonl.gz',10**100),
                    (BASE/'fixed-j-origin/mid128.jsonl.gz',10**100),(BASE/'fixed-j-origin/mid512.jsonl.gz',10**100)):
        with gzip.open(file,'rt') as f:
            for l in f:
                r=json.loads(l);k=tuple(r['abc'])
                if 'marks' in r and (k not in known or known[k][0]<bd):
                    known[k]=bd,[v[0] for v in r['marks']],str(file.relative_to(BASE))
    coprime={tuple(r['abc']) for group in json.loads((HERE/'coprime.json').read_bytes()).values() for r in group}
    candidates=[]
    for line in gzip.open(HERE/'one-shared.tsv.gz','rt'):
        B,C,a,b,c,*xs=map(int,line.split());abc=(a,b,c)
        if abc in coprime or xs:candidates.append((abc,xs))
    candidates.sort(key=lambda v:(not v[1],v[0]))
    with gzip.open(HERE/'exceptional-pell.jsonl.gz','wt',compresslevel=6) as fp:
        for abc,xs in candidates:
            if abc in known and known[abc][0]>=10**100:
                _,xx,prior=known[abc]
                r=dict(abc=abc,status='inherited',prior=prior,marks=[[x,isqrt(prod(1+a*x for a in abc))] for x in xx if x<=10**100])
            else:
                r=search(abc,10**100,30000)
            if 'marks' in r:
                assert [x for x,y in r['marks'] if x<=32768]==xs
                assert all(y*y==prod(1+a*x for a in abc) for x,y in r['marks'])
                if len(r['marks'])>=2 and abc[0]>1024: print(abc,r['marks'],flush=True)
            print(json.dumps(r,separators=(',',':')),file=fp,flush=True)
if __name__=='__main__':run()
