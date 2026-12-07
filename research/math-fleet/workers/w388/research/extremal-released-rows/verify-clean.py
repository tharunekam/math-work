"""Clean six-module theorem replay with registered Lean, fresh objects and individual axiom audits."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
source=Path(__file__).resolve().parent
stage=Path(sys.argv[1]).resolve()
stage.mkdir(parents=True,exist_ok=False)
lean=Path(sys.argv[2]).resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ver=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.33.1' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver
modlist=[('ExtremalRepacking',5),('TightPhases',3),('ExtractTight',1),('ResidueDomination',2),('AveragedRepair',1),('SplitRequests',4)]
env=dict(os.environ,LEAN_PATH=str(stage)+os.pathsep+os.environ.get('LEAN_PATH',''),LEAN_NUM_THREADS='1')
recs=[]
for n,count in modlist:
    s=stage/(n+'.lean');shutil.copy(source/s.name,s)
    o=s.with_suffix('.olean')
    cmd=[str(lean),'-j1','-M460','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(stage),'-o',str(o),str(s)]
    start=time.monotonic()
    c=subprocess.run(cmd,cwd=stage,env=env,capture_output=True)
    raw=c.stdout+c.stderr
    messages=[json.loads(x)for x in raw.splitlines() if x]
    audits=[row['data']for row in messages if 'axioms'in row['data']]
    names=set()
    for msg in audits:
        for name in re.findall(r'\[([^\]]*)\]',msg):
            names.update(name.split(', '))
    (stage/(n+'.log')).write_bytes(raw)
    ok=c.returncode==0 and count==len(audits) and all(x.get('severity')=='information'for x in messages) and names<={'propext','Quot.sound','Classical.choice'} and o.exists()
    recs.append(dict(module=n,source_sha256=sha(s),argv=cmd,exit=c.returncode,accepted=ok,object_sha256=sha(o) if o.exists()else None,seconds=round(time.monotonic()-start,3),stdout=raw.decode()))
    output=dict(version=ver,lean_sha256=sha(lean),lean_path=env['LEAN_PATH'],ld_preload=env.get('LD_PRELOAD'),modules=recs)
    (stage/'clean-replay.json').write_text(json.dumps(output,indent=2)+'\n')
    print(n,c.returncode,len(audits),ok,flush=True)
    if not ok:raise SystemExit(1)
