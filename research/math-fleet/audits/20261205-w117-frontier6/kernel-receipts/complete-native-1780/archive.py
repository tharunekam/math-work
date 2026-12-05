"""Read the original hosted archives, verify actual source/object bytes and persist distinct positives."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile

repo_name='tharunekam/math-work'
branch='research/math-fleet/aux-w117-frontier6'
repository=Path('evidence').resolve()
root=repository/'research/math-fleet/audits/20261205-w117-frontier6'
basis=root/'full-kernel-partition/strongest/hitting'
out=Path('verified').resolve()
out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
where=Path('research/math-fleet/audits/20261205-w117-frontier6/kernel-receipts/complete-native-1780/verified-source-bytes')
formula=repository/'research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf'
roster=basis/'regional-first-four/canonical-roster.json'
assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
assert sha(roster.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
guards=json.loads(roster.read_bytes())
def run(*args,cwd=None,check=True):
    return subprocess.run(args,cwd=cwd,check=check,capture_output=True)
def artifact(info,record):
    url=f'repos/{repo_name}/actions/artifacts/{record["id"]}'
    meta=json.loads(run('gh','api',url).stdout)
    assert meta['workflow_run']['id']==info['id'] and meta['workflow_run']['head_sha']==info['head']
    assert not meta['expired'] and meta['name']==record['name'] and meta['digest']==record['digest']
    b=run('gh','api',url+'/zip').stdout
    assert len(b)==meta['size_in_bytes']==record['bytes'] and 'sha256:'+sha(b)==record['digest']
    return b,zipfile.ZipFile(io.BytesIO(b))
records=json.loads((root/'kernel-receipts/complete-native-1780/authenticated-25-jobs.json').read_bytes())
new={1217,1382,1520,1525,1655,1704}
stored=set()
checks=[]
for shard in records:
    if shard['cohort']!='native':continue
    stamp=dict(id=shard['run'],head=shard['source'])
    official=dict(shard['archive'],name='W117-original-replayed-whole-guards-'+str(shard['part']))
    _,z=artifact(stamp,official)
    targets=json.loads(z.read('targets.json'))
    assert targets['head']==stamp['head'] and targets['source_sha256']==sha(formula.read_bytes())
    assert len(targets['records'])==len(shard['records'])==17
    assert {q['id'] for q in targets['records']}=={q['id'] for q in shard['records']}
    passes={q['id']:q for q in targets['records'] if q['exit']==20}
    assert {n:q['words'] for n,q in passes.items()}=={q['id']:q['ordinal_words'] for q in shard['records'] if q['ordinal_words'] is not None}
    for number,q in sorted(passes.items()):
        rec=json.loads(z.read(f'{number}.json'));gz=z.read(f'{number}.u16.gz');raw=gzip.decompress(gz)
        assert rec['guard']==guards[number] and rec['raw_sha256']==q['sha256']==sha(raw) and len(raw)==2*q['words']
        with tempfile.TemporaryDirectory() as tmp:
            fn=Path(tmp)/'actual.u16';fn.write_bytes(raw)
            check=json.loads(run('node',str(basis/'regional-first-four/check.cjs'),str(formula),str(roster),str(number),str(fn)).stdout)
        assert check==q['js_replay'] and check['nodes']==q['words']
        if number in new:
            (out/f'{number}.u16.gz').write_bytes(gz)
            (out/f'{number}.json').write_text(json.dumps(rec,indent=2)+'\n')
            stored.add(number)
        checks.append(dict(id=number,shard=shard['part'],source_job=shard['job'],artifact=official,independent_replay=check,
                           sha256=sha(raw),gzip_sha256=sha(gz),witness_kept=number in new))
assert len(checks)==53 and stored==new
(out/'replay.json').write_text(json.dumps(dict(receipt_run=os.environ['GITHUB_RUN_ID'],head=os.environ['GITHUB_SHA'],
    original_formula=sha(formula.read_bytes()),roster_sha256=sha(roster.read_bytes()),checked_source_cases=len(checks),
    all_original_outcomes=checks,retained=sorted(new),whole_H4_proved=False),indent=2)+'\n')
for attempt in range(8):
    run('git','fetch','--quiet','origin','refs/heads/'+branch,cwd=repository)
    run('git','switch','--detach','FETCH_HEAD',cwd=repository)
    dst=repository/where;dst.mkdir(parents=True,exist_ok=True)
    for source in out.iterdir():
        t=dst/source.name
        if t.exists():assert t.read_bytes()==source.read_bytes(),str(t)
        else:shutil.copyfile(source,t)
    run('git','add','--sparse','--',str(where),cwd=repository)
    if not run('git','diff','--cached','--quiet',cwd=repository,check=False).returncode:break
    run('git','-c','user.name=W117 proof archiver','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m','Green17 H4: archive six full original witnesses and independently replay all 53 successful source cases',cwd=repository)
    p=run('git','push','origin','HEAD:refs/heads/'+branch,cwd=repository,check=False)
    if p.returncode==0:break
    if not any(x in p.stderr for x in [b'non-fast-forward',b'fetch first',b'stale info']):raise RuntimeError(p.stderr)
    time.sleep(4)
else:raise RuntimeError('repeated branch movement')
print('Physically read all nine original archives and replayed',len(checks),'successful witnesses; retained',sorted(new),flush=True)
