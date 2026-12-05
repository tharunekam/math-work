from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import gzip,json
from family import params,search
p=Path(__file__).resolve().parent
def deep(r):
    c=r['c'];v=search([1,8,c],10**160,1000000)
    if v['status']=='completed':
        mm=dict(v['marks'])
        assert set(r['marks'])<=set(mm)
        assert [x for x in mm if x<=10**7 and x not in r['marks']]==[x for x,y in r['extras']]
        assert all(y*y==(x+1)*(8*x+1)*(c*x+1) for x,y in v['marks'])
    return dict(t=r['t'],**v)
if __name__=='__main__':
    source=(p/'small.jsonl').read_bytes()
    rows=list(map(json.loads,source.splitlines()));assert len(rows)==128
    for r,expected in zip(rows,params(65),strict=True):
        assert json.loads(json.dumps(expected))=={k:r[k] for k in expected}
        assert all(x not in r['marks'] and y*y==prod(1+a*x for a in (1,8,r['c'])) for x,y in r['extras'])
    with ProcessPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(deep,[r for r in rows if r['c']<=10**18]))
    (p/'small.jsonl.gz').write_bytes(gzip.compress(source,mtime=0))
    (p/'deep.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    print(json.dumps(dict(count=len(rows),orbits=2,indices=[1,64],bound=10**7,raw_sha256=sha256(source).hexdigest(),necessary_input_tests=sum(r['necessary_inputs'] for r in rows),extras=[dict(t=r['t'],c=r['c'],extra=r['extras']) for r in rows if r['extras']],deep_maximum_c=10**18,deep_input_max='10^160',deep_models=len(results),deep_skips=[r['abc'] for r in results if r['status']!='completed'],deep_more_than_four=[r for r in results if len(r.get('marks',[]))>=5]),indent=2))
