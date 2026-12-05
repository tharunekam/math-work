"""Restore and publish verified source fragments only on the existing W117 auxiliary branch."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

BRANCH='research/math-fleet/aux-w117-frontier6'
DEST=Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1242/rank-independent/hosted-progress')
REPO=Path('publish').resolve()
EVIDENCE=Path('evidence').resolve()
BASE=EVIDENCE/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1242/rank-independent/hosted'
OUT=Path('checked').resolve()
OUT.mkdir(exist_ok=True)
def run(*args,cwd=None,check=True):
    return subprocess.run(args,cwd=cwd,check=check,capture_output=True,text=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def refresh():
    run('git','fetch','--quiet','origin','refs/heads/'+BRANCH,cwd=REPO)
    run('git','switch','--detach','FETCH_HEAD',cwd=REPO)
def publish(src):
    state=json.loads((src/'state.json').read_bytes())
    target=DEST/src.name
    for retry in range(15):
        refresh()
        directory=REPO/target
        (directory/'tapes').mkdir(parents=True,exist_ok=True)
        old=json.loads((directory/'state.json').read_bytes()) if (directory/'state.json').is_file() else {}
        if old:
            assert old['root']==state['root'] and old['original_sha256']==state['original_sha256']
            for key,record in old['nodes'].items():
                if record['kind'] not in ['capped']:
                    assert state['nodes'].get(key)==record,'overlapping active source edits'
        for rec in state['nodes'].values():
            if rec['kind']!='ap':continue
            b=rec['bundle'];name=b['file'];assert Path(name).name==name
            local=src/'tapes'/name;dest=directory/'tapes'/name
            if dest.exists():
                assert sha(dest)==b['gz_sha256']
            else:
                assert sha(local)==b['gz_sha256']
                shutil.copyfile(local,dest)
        shutil.copyfile(src/'state.json',directory/'state.json')
        run('git','add','--sparse','--',str(target),cwd=REPO)
        if run('git','diff','--cached','--quiet',cwd=REPO,check=False).returncode==0:return
        counts=state['counts']
        message=f"Green17 H4: {'finish' if state['complete'] else 'preserve'} original 1242 third {state['root']} with {counts['ap']} checked AP trees and {counts['rup']} RUP closures"
        run('git','-c','user.name=W117 original source verifier','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m',message,cwd=REPO)
        p=run('git','push','origin','HEAD:refs/heads/'+BRANCH,cwd=REPO,check=False)
        if not p.returncode:
            print('Source checkpoint',src.name,counts,run('git','rev-parse','HEAD',cwd=REPO).stdout.strip(),flush=True)
            return
        if not any(s in p.stderr for s in ['non-fast-forward','fetch first','stale info']):raise RuntimeError(p.stderr)
        time.sleep(3+retry)
    raise RuntimeError('repeated active publications')
if sys.argv[1]=='publish':
    publish(Path(sys.argv[2]).resolve());sys.exit(0)
lane=int(sys.argv[2]);cfg=json.loads((BASE/'scope.json').read_bytes())
producer=Path('producer/research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/hit_original.c').resolve()
assert sha(producer)==cfg['native_source_sha256']
exe=Path(os.environ['RUNNER_TEMP'])/'hit-original'
run('gcc','-O3','-mpopcnt','-std=c11',str(producer),'-o',str(exe))
formula=EVIDENCE/'research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf'
roster=EVIDENCE/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/regional-first-four/canonical-roster.json'
engine=EVIDENCE/'research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1508/native-driver/engine.cjs'
assert sha(formula)==cfg['original_sha256'] and sha(roster)==cfg['roster_sha256'] and sha(engine)==cfg['engine_sha256']
for s,t in cfg['assigned'][lane]:
    refresh()
    src=REPO/DEST/f'third-1-{s}-{t}';dest=OUT/src.name
    if src.is_dir():shutil.copytree(src,dest,dirs_exist_ok=True)
    env=dict(os.environ,THIRD_MINUTES=str(300//len(cfg['assigned'][lane])))
    subprocess.run(['node',str(BASE/'solve.cjs'),str(BASE/'scope.json'),str(engine),str(formula),str(roster),str(OUT),
                    str(s),str(t),str(exe),str(Path(__file__).resolve())],check=True,env=env)
notes=[]
for s,t in cfg['assigned'][lane]:
    state=json.loads((OUT/f'third-1-{s}-{t}/state.json').read_bytes())
    notes.append(dict(prefix=state['root'],complete=state['complete'],counts=state['counts'],pending=len(state['pending'])))
(OUT/'hosted.json').write_text(json.dumps(dict(run=os.environ['GITHUB_RUN_ID'],head=os.environ['GITHUB_SHA'],lane=lane,
       source=cfg['original_sha256'],subtrees=notes,whole_H4_proved=False),indent=2)+'\n')
print('Genuine original scope',notes,flush=True)
