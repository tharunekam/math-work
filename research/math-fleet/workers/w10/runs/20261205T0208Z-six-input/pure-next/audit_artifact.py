"""Validate one immutable higher-shell artifact, its exceptions, and the replay receipt."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
from io import BytesIO
import argparse,gzip,json

def audit(archive,digest,commit,h):
    data=archive.read_bytes(); assert sha256(data).hexdigest()==digest
    prefix=f'shell-{h}-{h}'
    with ZipFile(BytesIO(data)) as z:
        assert all('/' not in s and s not in ('.','..') for s in z.namelist())
        assert z.read(f'source-{h}.txt').decode().strip()==commit
        assert 'sympy==1.14.0' in z.read(f'packages-{h}.txt').decode().lower()
        raw=z.read(prefix+'.jsonl'); compressed=z.read(prefix+'.jsonl.gz')
        assert gzip.decompress(compressed)==raw
        s=json.loads(z.read(prefix+'.summary.json')); replay=json.loads(z.read(prefix+'.replay.json'))
        rows=[json.loads(l) for l in raw.splitlines()]
    ids={(r['m'],r['n']) for r in rows}
    expected={(m,n) for m in range(h+1) for n in range(-h,h+1) if m+abs(n)==h and (m>0 or n>=0)}
    assert len(rows)==len(ids)==len(expected)==2*h and ids==expected
    assert all({c['j'] for c in r['charts']}==set(range(4)) and len(r['charts'])==4 for r in rows)
    cs=[c for r in rows for c in r['charts']]
    assert s['shell']==[h,h] and s['vectors']==len(rows) and s['charts']==len(cs)
    assert s['distinct']==len({c['signature'] for c in cs})
    assert sha256(raw).hexdigest()==s['jsonl_sha256'] and sha256(compressed).hexdigest()==s['gzip_sha256']
    assert s['direct_pell_chart_parameter_tests']==sum(c['specializations'] for c in cs)==replay['independent_group_addition_checks']
    assert replay['vectors']==len(rows) and replay['source']==prefix+'.jsonl' and replay['result']=='all integral values and poles agree'
    assert s['poles']==[r for r in rows if any(c['poles'] for c in r['charts'])]
    assert s['polynomial']==[r for r in rows if any(c['bound'] is None for c in r['charts'])]
    assert s['integral']==[r for r in rows if any(c['integral'] for c in r['charts'])]
    return dict(height=h,source=commit,artifact_sha256=digest,vectors=len(rows),charts=len(cs),distinct=s['distinct'],independent_finite_tests=replay['independent_group_addition_checks'],poles=s['poles'],polynomial=s['polynomial'],integral=s['integral'])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path);p.add_argument('digest');p.add_argument('commit');p.add_argument('height',type=int)
    t=p.parse_args();print(json.dumps(audit(t.archive,t.digest,t.commit,t.height),indent=2))
