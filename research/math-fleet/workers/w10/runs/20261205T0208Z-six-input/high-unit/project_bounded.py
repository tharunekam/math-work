"""All-input projections through 10^100 for retained c no larger than 10^18."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import prod
from pathlib import Path
import argparse,json,sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'signature/prerequisites'))
import follow
factor_one=lru_cache(maxsize=8192)(follow.factors)

def project(row):
    b,c=row['b'],row['c']
    fact={n:factor_one(n) for n in (1,b,c,b-1,c-1,c-b)}
    for d,e in [(b-1,c-1),(b-1,c-b),(c-b,c-1)]:
        m=dict(Counter(fact[d])+Counter(fact[e]))
        assert prod(q**v for q,v in m.items())==d*e
        fact[d*e]=m
    original=follow.factors
    try:
        follow.factors=fact.__getitem__
        result=follow.search([1,b,c],10**100,1000000)
    finally:follow.factors=original
    if result['status']=='completed':
        assert [s for s in result['marks'] if s[0]<=10**6]==list(map(tuple,row['marks']))
    return result

if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('input',type=Path);q.add_argument('output',type=Path);q.add_argument('--cap',type=int,default=10**18)
    t=q.parse_args();assert t.cap<=10**18
    rows=[r for r in map(json.loads,t.input.read_text().splitlines()) if r['c']<=t.cap]
    completed=set()
    if t.output.exists():
        for line in t.output.read_text().splitlines():
            r=json.loads(line)
            assert r['status']=='completed' and int(r['bound'])==10**100
            _,b,c=r['abc']; assert (b,c) not in completed
            completed.add((b,c))
    assert completed<={(r['b'],r['c']) for r in rows}
    pending=[r for r in rows if (r['b'],r['c']) not in completed]
    with ProcessPoolExecutor(max_workers=3) as pool,t.output.open('a',buffering=1) as f:
        for z in pool.map(project,pending,chunksize=1):
            f.write(json.dumps(z,separators=(',',':'))+'\n')
            if len(z.get('marks',[]))>=6:print('SIX',z,flush=True)
    print(len(rows))
