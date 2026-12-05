from pathlib import Path
from hashlib import sha256
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import isqrt,prod
import gzip,json,sys
p=Path(__file__).resolve().parent;sys.path.insert(0,str(p.parent/'signature/prerequisites'))
from follow import search

def lift(abc):
    r=search(list(abc),10**160,6000000);assert r['status']=='completed';return r

if __name__=='__main__':
    src=(p/'four-keep3.jsonl').read_bytes();rows=list(map(json.loads,src.splitlines()))
    seeds={tuple(t['abc']):dict(t['marks']) for t in json.loads((p/'four-seeds.json').read_text())}
    assert len(rows)==3*len(seeds)==len({(tuple(t['source']),t['removed']) for t in rows})
    targets={}
    for t in rows:
        assert int(t['height'])==10**25 and t['needed']==3
        m=seeds[tuple(t['source'])]
        assert len(t['pairs'])==3 and all(x['anchors'][0] in m and x['anchors'][1] in m for x in t['pairs'])
        assert sum(z['replacement']==t['removed'] for z in t['retained'])==1
        for z in t['retained']:
            abc=tuple(z['abc'])
            assert [w for w in abc if w!=z['replacement']]==[w for w in t['source'] if w!=t['removed']]
            good=[]
            for x in sorted(m):
                v=prod(1+a*x for a in abc);y=isqrt(v)
                if y*y==v:good.append([x,y])
            assert good==z['marks'] and len(good)>=3
            if z['replacement']!=t['removed']:
                targets.setdefault(abc,[]).append(dict(source=t['source'],marks=good))
    with ProcessPoolExecutor(max_workers=3) as pool: projections=list(pool.map(lift,sorted(targets)))
    for r in projections:
        rr=dict(r['marks']);abc=tuple(r['abc'])
        assert all(y*y==prod(1+a*x for a in abc) for x,y in r['marks'])
        assert all(rr[x]==y for t in targets[abc] for x,y in t['marks'])
    (p/'four-keep3.jsonl.gz').write_bytes(gzip.compress(src,mtime=0))
    print(json.dumps(dict(original_models=len(seeds),systems=sum(len(t['pairs']) for t in rows),candidates=sum(t['union'] for t in rows),height='10^25',required_old_marks=3,retained_alternate_count=len(targets),replacement_edges=sum(map(len,targets.values())),projected_input_ceiling='10^160',projection_histogram=dict(Counter(len(r['marks']) for r in projections)),alternate_projections=projections,ledger_sha256=sha256(src).hexdigest()),indent=2))
