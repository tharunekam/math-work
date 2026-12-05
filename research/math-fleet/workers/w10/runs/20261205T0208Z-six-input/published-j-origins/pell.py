"""Follow all primary new models. Reuse genuine complete earlier receipts when possible."""
import gzip
import json
from math import isqrt,prod
from origins import HERE, previous
from follow import search

bound=10**100
prior=previous()
with gzip.open(HERE/'origins.tsv.gz','rt') as f,gzip.open(HERE/'pell.jsonl.gz','wt',compresslevel=6) as stream:
    for line in f:
        B,C,a,b,c,*seeds=map(int,line.split()); abc=(a,b,c)
        if abc in prior and prior[abc][0]>=bound:
            marks=[]
            for x in prior[abc][1]:
                if x<=bound:
                    F=prod(1+s*x for s in abc);y=isqrt(F);assert y*y==F
                    marks.append([x,y])
            r=dict(status='inherited',abc=abc,marks=marks,prior=prior[abc][2])
        else:
            r=search(abc,bound,30000)
            r.pop('bound',None)
        if 'marks' in r:
            assert [x for x,y in r['marks'] if x<=32768]==seeds
            if len(r['marks'])>=5:print(abc,[x for x,y in r['marks']],flush=True)
        print(json.dumps(r,separators=(',',':')),file=stream)
