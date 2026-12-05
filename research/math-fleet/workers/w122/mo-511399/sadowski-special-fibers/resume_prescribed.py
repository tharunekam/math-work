"""Resume the remaining prescribed-curve census in immutable, validated packets."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from functools import lru_cache
from math import prod
from itertools import combinations
import gzip, json, base64, os, sys
from sympy import factorint
from stream_wide import data_index,make
from segments import rank_rows,rows
from independent_wide import independence
from certify_prescribed import lower_rank
from norm_cover import verified_norm_cover
root=Path(__file__).resolve().parent
archive=root/'wide-global'
@lru_cache(maxsize=1)
def model_data():
    return data_index()
@lru_cache(maxsize=8)
def source_ranks(shard):
    known={tuple(z['abc']):z for z in rank_rows(root,shard)}
    for source in sorted(root.glob('wide-recovery-*.jsonl')):
        for r in rows(source):
            if r.get('uniform_bounds_passed'):known[tuple(r['abc'])]=r
    rank9=root/'wide-rank-nine-15352.json'
    if rank9.exists():
        r=json.loads(rank9.read_bytes())
        if 'reduced' in r and 'abc' in r:known[tuple(r['abc'])]=r
    return known
def build(item):
    shard,j=item
    name='shard-%d-from-%04d.json.gz.b64'%(shard,j)
    dst=archive/name
    if dst.is_file():
        return name
    models=model_data()
    checks=make(shard,models,source_ranks(shard),{},j,min(j+50,2004))
    exceptions={r['index']:r for r in json.loads((root/'forty-one-exceptions.json').read_bytes())['models']}
    assert [i for i,r,p in checks]==list(range(8*j+shard,min(16032,8*(j+50)),8))
    for record in checks:
        idx,r,p = record
        abc=models[idx]['abc'];assert r['abc']==abc
        if not p or 'marks' not in p:
            if idx in exceptions:
                assert exceptions[idx]['abc']==abc
                continue
            p = verified_norm_cover(idx, tuple(abc))
            record[2] = p
        if p.get('method') == 'effective-pell-orbits':
            assert p == verified_norm_cover(idx, tuple(abc))
        else:
            assert p['abc']==abc and p['rank']==r['lower']==r['upper']==len(r['reduced'])
            a,b,c=abc;roots=[a*b,a*c,b*c];f=factorint(16*prod((x-y)**2 for x,y in combinations(roots,2)))
            rank,_=lower_rank(abc,r['reduced'],sorted(f.items()));assert rank==p['kummer']
            if rank!=p['rank']:
                assert independence(abc,r['reduced'],[-1]+sorted(f))['free_rank']==p['rank']
        assert set(map(tuple,models[idx]['marks']))<=set(map(tuple,p['marks']))
        assert all(x>0 and y>0 and y*y==prod(1+x*t for t in abc) for x,y in p['marks'])
    data=gzip.compress(json.dumps(checks,default=int,separators=(',',':')).encode(),mtime=0)
    out=base64.b64encode(data)+b'\n';assert json.loads(gzip.decompress(base64.b64decode(out)))==json.loads(json.dumps(checks,default=int))
    dst.write_bytes(out);print('verified',shard,j,len(checks),flush=True);return name
if __name__=='__main__':
    j=int(sys.argv[1]);assert 0<=j<=2000 and j%50==0
    with ProcessPoolExecutor(max_workers=2) as e: assert len(list(e.map(build,[(s,j) for s in range(8)])))==8
