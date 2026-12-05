"""Enumerate the remaining disjoint rank-14 prefixes and archive every checked witness."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

BRANCH='research/math-fleet/aux-w117-frontier6'
DEST=Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1242/parity-profile/rank14/checked')
ROOT=Path('evidence').resolve()
PUBLISH=Path('publish').resolve()
BASE=ROOT/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1242/parity-profile/rank14'
FORMULA=ROOT/'research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf'
ROSTER=ROOT/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/regional-first-four/canonical-roster.json'
SOURCE=Path(os.environ['RUNNER_TEMP'])/'w117-rank14-bin'
OUT=Path('checked').resolve()
OUT.mkdir(exist_ok=True)
lane=int(sys.argv[1])
def run(*args,cwd=None,check=True):
    return subprocess.run(args,cwd=cwd,check=check,capture_output=True,text=True)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def refresh():
    run('git','fetch','--quiet','origin','refs/heads/'+BRANCH,cwd=PUBLISH)
    run('git','switch','--detach','FETCH_HEAD',cwd=PUBLISH)
def validated_pair(where,key,candidate):
    meta=where/(key+'.json')
    if not meta.exists():return False
    rec=json.loads(meta.read_bytes())
    raw=where/(key+'.jsonl.gz')
    assert rec['case']==1242 and rec['rank']==14 and rec['prefix']==candidate
    assert rec['source']==sha(FORMULA) and rec['roster']==sha(ROSTER)
    assert rec['projection']==sha(BASE/'projected-original.cnf') and sha(raw)==rec['gzip_sha256']
    return True
def push(keys):
    for retry in range(15):
        refresh()
        dest=PUBLISH/DEST/('lane-'+str(lane))
        dest.mkdir(parents=True,exist_ok=True)
        for key in keys:
            metadata=json.loads((OUT/(key+'.json')).read_bytes())
            if validated_pair(dest,key,metadata['prefix']):continue
            for ext in ['.json','.jsonl.gz']:
                shutil.copyfile(OUT/(key+ext),dest/(key+ext))
        run('git','add','--sparse','--',str(DEST/('lane-'+str(lane))),cwd=PUBLISH)
        if run('git','diff','--cached','--quiet',cwd=PUBLISH,check=False).returncode==0:return
        all_meta=[json.loads((OUT/(key+'.json')).read_bytes()) for key in keys]
        total=sum(m['profiles'] for m in all_meta)
        run('git','-c','user.name=W117 original source auditor','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com',
            'commit','-m',f'Green17 H4: archive {len(keys)} exact rank-14 prefix counts and original source proofs for {total} profiles',cwd=PUBLISH)
        result=run('git','push','origin','HEAD:refs/heads/'+BRANCH,cwd=PUBLISH,check=False)
        if result.returncode==0:
            print('Pushed checked original rank-14 scope',keys,run('git','rev-parse','HEAD',cwd=PUBLISH).stdout.strip(),flush=True)
            return
        if not any(s in result.stderr for s in ['non-fast-forward','fetch first','stale info']):raise RuntimeError(result.stderr)
        time.sleep(3+retry)
    raise RuntimeError('branch continually moved')
run('g++','-std=c++20','-O3','-DNDEBUG',str(BASE/'rank.cpp'),'-o',str(SOURCE))
cli=['node',str(BASE/'certify.cjs')]
def invoke(mode,*args):
    cmd=cli+[mode,str(BASE),str(FORMULA),str(ROSTER),str(SOURCE),str(OUT)]+list(map(str,args))
    subprocess.run(cmd,check=True)
invoke('self-test')
refresh()
finished={(17,18),(17,31),(18,32),(17,33),(17,34),(18,34),(18,35)}
pairs=[(s,t) for s in [17,18] for t in range(s+1,s+18) if (s,t) not in finished]
assert len(pairs)==27
work=pairs[lane::6]
pending=[];last=time.monotonic()
for s,t in work:
    for u in range(t+1,t+18):
        prefix=[1,s,t,u]
        key='-'.join(map(str,prefix))
        existing=PUBLISH/DEST/('lane-'+str(lane))
        if validated_pair(existing,key,prefix):
            for ext in ['.json','.jsonl.gz']:shutil.copyfile(existing/(key+ext),OUT/(key+ext))
            continue
        invoke('prefix',s,t,u)
        assert validated_pair(OUT,key,prefix)
        pending.append(key)
        if time.monotonic()-last>720:
            push(pending);pending=[];last=time.monotonic()
    if pending:
        push(pending);pending=[];last=time.monotonic()
summaries=[json.loads(p.read_bytes()) for p in sorted(OUT.glob('*.json')) if p.name!='hosted.json']
assert len(summaries)==17*len(work)
overall=dict(lane=lane,source_head=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],
             fixed_prefixes=work,checked_fourth_prefixes=len(summaries),
             profiles=sum(m['profiles'] for m in summaries),open_profiles=sum(m['counts']['unresolved'] for m in summaries),
             counts={k:sum(m['counts'][k] for m in summaries)for k in ['subsumed','rup','ap','words']},whole_H4_proved=False)
(OUT/'hosted.json').write_text(json.dumps(overall,indent=2)+'\n')
print('Verified exact rank-fourteen disjoint range',json.dumps(overall),flush=True)
