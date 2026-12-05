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
where=Path('research/math-fleet/audits/20261205-w117-frontier6/kernel-receipts/verified-regional-1201-1204-and-native-1215-1714')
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
ordinary=json.loads((root/'kernel-receipts/ordinary-612-including-1201-1204.json').read_bytes())
completed=[]
for rec in ordinary['records']:
    number=rec['id']; info=ordinary['run']
    data,z=artifact(info,rec['artifact'])
    doc=json.loads(z.read('verified.json'))
    assert doc['canonical_guard_ids']==[number] and doc['head']==info['head'] and '4.33.1' in doc['lean']
    assert doc['roster_sha256']==sha(roster.read_bytes()) and doc['root_formula_sha256']==sha(formula.read_bytes())
    bundle=z.read('sources-and-objects.tgz');assert sha(bundle)==doc['archive_sha256']
    total=0
    with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as tar:
        hashes=doc['source_object_sha256']
        assert set(m.name for m in tar if m.isfile())==set(hashes)
        for name,digest in hashes.items():
            assert Path(name).name==name
            b=tar.extractfile(name).read();assert sha(b)==digest;total+=1
        src=tar.extractfile(f'CanonicalCase{number}Original.lean').read().decode()
    m=re.search(r'^def sourceGuard : List \(Literal Nat\) := \[(.*?)\]$',src,re.M);assert m
    signed=[(1+int(n))*(1 if t=='true' else -1)for n,t in re.findall(r'\((\d+),(true|false)\)',m[1])]
    assert signed==guards[number] and f'(historicalTree.guards [])[{number}]!' in src
    log=z.read(f'CanonicalCase{number}Original.log').decode();assert rec['canonical_theorem'] in log
    for line in z.read('steps.jsonl').decode().splitlines():
        obs=json.loads(line);assert obs['exit']==0 and 'sorryAx' not in obs['stdout'] and 'warning:' not in obs['stdout']
    (out/f'kernel-{number}.zip').write_bytes(data)
    completed.append(dict(kind='ordinary-canonical',id=number,job=rec['job'],artifact=rec['artifact'],object_count=total,axiom_stdout=log,guard=signed,ordinals=rec['generated']['original_words']))
native=json.loads((basis/'native-adaptive/portfolio-direct/authenticated-first-2-shards.json').read_bytes())
new=set(native['new_ids']); stored=set()
for shard in native['shards']:
    stamp=native['run'];_,z=artifact(stamp,shard['artifact'])
    targets=json.loads(z.read('targets.json'))
    assert targets['head']==stamp['head'] and targets['source_sha256']==sha(formula.read_bytes())
    passes={q['id']:q for q in targets['records'] if q['exit']==20}
    assert set(passes)=={q['id'] for q in shard['actual_solved']}
    for number,q in sorted(passes.items()):
        rec=json.loads(z.read(f'{number}.json'));gz=z.read(f'{number}.u16.gz');raw=gzip.decompress(gz)
        assert rec['guard']==guards[number] and rec['raw_sha256']==q['sha256']==sha(raw) and len(raw)==2*q['words']
        with tempfile.TemporaryDirectory() as tmp:
            fn=Path(tmp)/'actual.u16';fn.write_bytes(raw)
            checked=json.loads(run('node',str(basis/'regional-first-four/check.cjs'),str(formula),str(roster),str(number),str(fn)).stdout)
        assert checked==q['js_replay'] and checked['nodes']==q['words']
        if number in new:
            (out/f'{number}.u16.gz').write_bytes(gz)
            (out/f'{number}.json').write_text(json.dumps(rec,indent=2)+'\n')
            stored.add(number)
        completed.append(dict(kind='original-AP',id=number,checked=checked,raw_sha256=sha(raw),compressed_sha256=sha(gz),source_asset=shard['artifact']['id'],witness_saved=number in new))
assert stored==new
(out/'verified.json').write_text(json.dumps(dict(receipt_run=os.environ['GITHUB_RUN_ID'],head=os.environ['GITHUB_SHA'],ordinary_total=612,native_floor=1768,outputs=completed,whole_H4_proved=False),indent=2)+'\n')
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
    run('git','-c','user.name=W117 proof archiver','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m','W117 preserve four original kernel archives and two 13.4-million-word source witnesses',cwd=repository)
    p=run('git','push','origin','HEAD:refs/heads/'+branch,cwd=repository,check=False)
    if p.returncode==0:break
    if not any(x in p.stderr for x in [b'non-fast-forward',b'fetch first',b'stale info']):raise RuntimeError(p.stderr)
    time.sleep(4)
else:raise RuntimeError('repeated branch movement')
print('Physical original artifacts read and rebound',sorted(new),[r['id']for r in ordinary['records']],flush=True)
