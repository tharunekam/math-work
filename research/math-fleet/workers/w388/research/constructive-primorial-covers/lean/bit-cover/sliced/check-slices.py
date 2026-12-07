"""Replay each split 760695-site obligation in a new genuine kernel process."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

def digest(raw): return hashlib.sha256(raw).hexdigest()

p=argparse.ArgumentParser()
p.add_argument('stage',type=Path)
p.add_argument('lean',type=Path)
p.add_argument('dependencies',type=Path)
p.add_argument('--resume',action='store_true')
args=p.parse_args()
stage=args.stage.resolve(); deps=args.dependencies.resolve()
manifest=json.loads((stage/'slices.json').read_bytes())
lean=str(args.lean.resolve())
version=subprocess.check_output([lean,'--version']).decode().strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
paths=[str(stage),str(deps)]
if os.environ.get('LEAN_PATH'): paths.append(os.environ['LEAN_PATH'])
env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths),LEAN_NUM_THREADS='1')
for name in manifest['order']:
    src=stage/(name+'.lean'); obj=stage/(name+'.olean')
    sha=manifest['sources'][src.name];assert digest(src.read_bytes())==sha
    receipt=stage/(name+'.receipt.json');log=stage/(name+'.log')
    if args.resume and obj.exists() and receipt.exists():
        prior=json.loads(receipt.read_bytes())
        if prior.get('accepted') and prior['source_sha256']==sha and prior['olean_sha256']==digest(obj.read_bytes()) and prior['stdout_sha256']==digest(log.read_bytes()):
            continue
    if obj.exists(): obj.unlink()
    cmd=[lean,'-j1','-M1350','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(stage),'-o',str(obj),str(src)]
    start=time.monotonic()
    sub=subprocess.run(cmd,cwd=stage,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    log.write_bytes(sub.stdout)
    messages=[json.loads(l) for l in sub.stdout.decode().splitlines() if l.strip()]
    diagnostics=[m for m in messages if m.get('severity') in ('error','warning')]
    audits=[m['data'] for m in messages if 'axioms' in m.get('data','')]
    expected=0 if name=='Bit10070Anchor' else 1
    allowed={'Classical.choice','propext','Quot.sound'}
    ax=[a for m in audits for g in re.findall(r'\[([^\]]*)\]',m) for a in g.split(', ')]
    okay=sub.returncode==0 and not diagnostics and len(audits)==expected and set(ax)<=allowed and obj.exists()
    record=dict(module=name,accepted=okay,exit=sub.returncode,argv=cmd,lean=version,lean_path=env['LEAN_PATH'],
                elapsed=round(time.monotonic()-start,3),source_sha256=sha,stdout_sha256=digest(sub.stdout),
                olean_sha256=digest(obj.read_bytes()) if obj.exists() else None,audits=audits)
    receipt.write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
    print(name,sub.returncode,okay,record['elapsed'],flush=True)
    if not okay:
        print(json.dumps(diagnostics)[:2000],flush=True)
        raise SystemExit(1)
