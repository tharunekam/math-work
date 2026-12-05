"""Compile the exact finite-ring packet and check every named declaration once more on a fresh import."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

packet, mathlib, results = (Path(x).resolve() for x in sys.argv[1:])
results.mkdir(parents=True, exist_ok=True)
objects = results / 'objects'
objects.mkdir(exist_ok=True)
manifest = json.loads((packet/'sources.json').read_text())
source_digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def command(args,cwd):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()
def record():
    (results/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
report = {'source_commit':command(['git','rev-parse','HEAD'],packet),'mathlib':command(['git','rev-parse','HEAD'],mathlib),
          'compiler':command(['lean','--version'],mathlib),'source_manifest':manifest,
          'steps':{},'dependencies':{},'verdict':'incomplete'}
record()
assert report['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
assert 'version 4.33.1' in report['compiler'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in report['compiler']
import_re=re.compile(r'^\s*(?:(?:public|meta|private)\s+)*import\s+([A-Za-z0-9_.]+)',re.M)
roots=set()
known=set()
for module,row in manifest.items():
    src=packet/(module+'.lean')
    assert row['sha256']==source_digest(src),module
    data=src.read_text()
    assert not re.search(r'^\s*(?:axiom|sorry|admit)\b',data,re.M),module
    imports=import_re.findall(data)
    report['dependencies'][module]=imports
    for dep in imports:
        if dep.startswith('Mathlib.'):roots.add(dep.replace('.','/')+'.lean')
        else:assert dep in known or dep in {'Init','Std','Lean'} or dep.startswith(('Init.','Std.','Lean.')),(module,dep)
    known.add(module)
record()
def run(label,args,cwd,env=None):
    started=time.monotonic();log=results/(label+'.log')
    with log.open('w') as file:
        task=subprocess.run(args,cwd=cwd,env=env,stdout=file,stderr=subprocess.STDOUT)
    report['steps'][label]={'exit':task.returncode,'seconds':round(time.monotonic()-started,3),'stdout_sha256':source_digest(log)}
    record()
    if task.returncode:
        print(log.read_text()[-14000:],flush=True)
    return task.returncode
for attempt in range(1,4):
    if run('cache-'+str(attempt),['lake','exe','cache','get',*sorted(roots)],mathlib)==0:break
    time.sleep(15)
else:raise SystemExit('cache setup failed')
lean=command(['elan','which','lean'],mathlib)
lean_paths=[str((mathlib/s).resolve()) for s in command(['lake','env','printenv','LEAN_PATH'],mathlib).split(os.pathsep) if s]
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(objects),*lean_paths])}
symbols=[]
failed=[]
for module,row in manifest.items():
    symbols.extend(row['declarations'])
    print('Checking',module,flush=True)
    if run(module,[lean,'-j1','-o',str(objects/(module+'.olean')),module+'.lean'],packet,env):
        failed.append(module);continue
    log=(results/(module+'.log')).read_text()
    if 'sorryAx' in log or "declaration uses 'sorry'" in log:
        failed.append(module);continue
    report['steps'][module]['object_sha256']=source_digest(objects/(module+'.olean'))
report['failed']=failed
successful=[m for m in manifest if m not in failed]
symbols=[n for m in successful for n in manifest[m]['declarations']]
report['compiled_modules']=successful
report['failed']=failed
report['verdict']='pending fresh import'
record()
probe=''.join('import '+m+'\n' for m in successful)+''.join('#check '+s+'\n#print axioms '+s+'\n' for s in symbols)
(results/'Fresh.lean').write_text(probe)
if run('fresh',[lean,'-j1','Fresh.lean'],results,env):
    report['verdict']='fresh import failed';record();raise SystemExit(1)
raw=(results/'fresh.log').read_text()
proofs={}
for s in symbols:
    pat="'"+re.escape(s)+"' "
    row=re.search(pat+r'depends on axioms: \[([^\]]*)\]',raw)
    if row:actual=set(row[1].split(', '))
    else:
        assert re.search(pat+r'does not depend on any axioms',raw),s
        actual=set()
    assert actual<= {'propext','Classical.choice','Quot.sound'},(s,actual)
    proofs[s]=sorted(actual)
report['declarations']=proofs
report['module_verdicts']={m:('failed' if m in failed else 'accepted') for m in manifest}
report['verdict']='failed' if failed else 'accepted';record()
print('Fresh-imported',len(proofs),'declarations.',flush=True)

if failed:raise SystemExit(1)
