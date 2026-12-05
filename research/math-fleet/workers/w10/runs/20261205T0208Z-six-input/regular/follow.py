from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from math import isqrt,prod
import gzip,hashlib,importlib.util,json,sys
here=Path(__file__).resolve().parent
prereq=here.parent/'signature/prerequisites'
sys.path.insert(0,str(prereq))
spec=importlib.util.spec_from_file_location('norm_projection',prereq/'follow.py')
norm=importlib.util.module_from_spec(spec);spec.loader.exec_module(norm)

def solve(row):
    a,b,c,q,anchors=row
    # Factor each difference separately; the original plan verifies primality.
    # The general projection is compiled from the unmodified sibling source except for this factoring identity.
    r=norm.search((a,b,c),10**80,100000)
    if r['status']=='completed':
        ms=dict(r['marks'])
        assert q in ms and [x for x in ms if 4<=x<=160 and x!=q]==anchors
        assert all(prod(1+d*x for d in (a,b,c))==y*y for x,y in ms.items())
    return r

def split_factors(m,n):
    f=norm.factors(abs(m)).copy()
    for p,e in norm.factors(abs(n)).items():f[p]=f.get(p,0)+e
    return f
def patch():
    import inspect
    src=inspect.getsource(norm.plan)
    before='factors(abs((a-c)*(b-c)))'; assert src.count(before)==1
    norm.__dict__['split_factors']=split_factors
    exec(src.replace(before,'split_factors(a-c,b-c)'),norm.__dict__)
patch()

if __name__=='__main__':
    raw=(here/'high.jsonl').read_bytes()
    rs=list(map(json.loads,raw.splitlines()))
    assert len(rs)==1470 and {(r['a'],r['b']) for r in rs}=={(a,b) for a in range(10,31) for b in range(a+1,91)}
    jobs=[(r['a'],r['b'],c,q,xs) for r in rs for c,q,xs in r['repeated']]
    log=here/'pell.jsonl'
    seen={tuple(j['abc']) for j in map(json.loads,log.read_text().splitlines())} if log.exists() else set()
    with ProcessPoolExecutor(max_workers=3) as pool,log.open('a',buffering=1) as out:
        for row in pool.map(solve,(z for z in jobs if z[:3] not in seen),chunksize=3):
            if len(row.get('marks',[]))>=5:print(row,flush=True)
            out.write(json.dumps(row,separators=(',',':'))+'\n')
    rows=list(map(json.loads,log.read_text().splitlines()))
    assert len(rows)==len(seen|{z[:3] for z in jobs})==len(jobs)
    done=[r for r in rows if r['status']=='completed']
    digests={}
    for f in ['high.jsonl','pell.jsonl']:
        dat=(here/f).read_bytes(); gz=gzip.compress(dat,mtime=0);(here/(f+'.gz')).write_bytes(gz)
        digests[f]={'raw_sha256':hashlib.sha256(dat).hexdigest(),'gzip_sha256':hashlib.sha256(gz).hexdigest()}
    out=dict(systems=len(rs),models_with_at_least_one_additional_small_mark=sum(r['once_or_more'] for r in rs),models_with_two_or_more=len(jobs),small_extra_mark_histogram=dict(Counter(len(z[-1]) for z in jobs)),projected_through='10^80',status=dict(Counter(r['status'] for r in rows)),histogram=dict(Counter(len(r['marks']) for r in done)),rich=[r for r in done if len(r['marks'])>=4],skipped=[r for r in rows if r['status']!='completed'],digests=digests)
    print({k:v for k,v in out.items() if k not in ('digests','rich','skipped')})
    (here/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
