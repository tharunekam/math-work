"""Compile the unconditional declarations only after both original dependency audits passed."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

root=Path(os.environ['GITHUB_WORKSPACE'])
ground=root/'results'
analytic=ground/'rosser-band-model'
source=root/'evidence/research/math-fleet/workers/w843/research/rosser-band-model/Unconditional.lean'
out=ground/'unconditional'
out.mkdir(exist_ok=True)
sha=lambda p:sha256(p.read_bytes()).hexdigest()
take=lambda p:json.loads(p.read_bytes())
ground_status=take(ground/'result.json')
math=take(analytic/'complete.json')
grec=take(ground/'records.json')
mrec=take(analytic/'commands.json')
if not ground_status['complete'] or ground_status['mode']!='join' or ground_status['worker']!=os.environ['GITHUB_SHA'] or ground_status['transitions_checked']!=81:
    raise ValueError('all 81 original integer transitions must pass')
if not math['complete'] or not math['target_accepted'] or math['source_commit']!=os.environ['GITHUB_SHA']:
    raise ValueError('incomplete mathematical checker')
native=take(root/'verified-native-asset.json')
lean=Path(native['lean'])
if sha(lean)!=native['sha256'] or native['version']!=ground_status['lean']:
    raise ValueError('compiler changed')
gobj=ground/'objects'; mobj=analytic/'objects'
for n in ['HornerFull','HornerCertificate']:
    if sha(gobj/(n+'.olean'))!=grec[n]['object_sha256'] or grec[n]['status']!='ACCEPTED': raise ValueError(n)
for n in ['RegisteredRange','FiveHalves','HornerCertificate']:
    if sha(mobj/(n+'.olean'))!=mrec[n]['olean_sha256'] or mrec[n]['status']!='accepted': raise ValueError(n)
if sha(gobj/'HornerCertificate.olean')!=sha(mobj/'HornerCertificate.olean'):
    raise ValueError('the two independently checked copies of the Horner root definition differ')
if sha(source)!='945d00a4f444ea285dbcdd09ba1d9077fd570ad511894d12a9b27eb6dd390668': raise ValueError('unconditional source changed')
local=out/'Unconditional.lean';shutil.copyfile(source,local)
target=out/'Unconditional.olean'
command=[str(lean),'-j1','-DwarningAsError=true','--root='+str(out),'-o',str(target),str(local)]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(mobj),str(gobj),os.environ['LEAN_PATH']]))
began=time.monotonic()
p=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=out/'stdout.txt';log.write_bytes(p.stdout)
expected=['Fleet687.Rosser.verified_half_five','Fleet687.Rosser.verified_registered_range']
actual={}
for line in p.stdout.decode('utf-8','replace').splitlines():
    if not line.strip(): continue
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line.strip())
    z=re.fullmatch(r"'([^']+)' does not depend on any axioms",line.strip())
    if not (m or z): raise ValueError('unclean output: '+line)
    name=(m or z).group(1)
    if name in actual: raise ValueError('duplicate axiom line')
    actual[name]=[a.strip() for a in m.group(2).split(',') if a.strip()] if m else []
good=p.returncode==0 and target.is_file() and target.stat().st_size>0 and list(actual)==expected and all(set(xs)<={'propext','Classical.choice','Quot.sound'} for xs in actual.values())
receipt={'status':'ACCEPTED' if good else 'FAILED','kernel_exit':p.returncode,'worker':os.environ['GITHUB_SHA'],'version':native['version'],
    'ordinary_transition_count':81,'ground_source_sha256':grec['HornerFull']['source_sha256'],'ground_object_sha256':grec['HornerFull']['object_sha256'],
    'all_analytic_exports':math['accepted_exports'],'registered_range':mrec['RegisteredRange']['olean_sha256'],'sha256':sha(local),
    'object_sha256':sha(target) if target.is_file() else None,'stdout_sha256':sha(log),'axioms':actual,'command':command,'elapsed':time.monotonic()-began}
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(receipt),flush=True)
if not good: sys.exit(1)
