"""Compile each module under the pinned Lean environment and retain diagnostics."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

out = Path('/out')
logs = out/'modules'
logs.mkdir(exist_ok=True)
env = {**os.environ, 'LEAN_PATH': str(Path.cwd())+os.pathsep+os.environ.get('LEAN_PATH','')}
modules = json.loads(Path('check_modules.json').read_bytes())
state = {}
for module in modules:
    name = module['name']
    if any(state[dep]['status'] != 'passed' for dep in module['dependencies']):
        state[name] = {'status':'blocked','dependencies':module['dependencies']}
    else:
        command = ['lean','-j1','--json','-DwarningAsError=true','-o',name+'.olean',name+'.lean']
        with (logs/(name+'.jsonl')).open('wb') as stdout, (logs/(name+'.stderr')).open('wb') as stderr:
            try:
                code = subprocess.run(command,stdout=stdout,stderr=stderr,env=env,timeout=900).returncode
            except subprocess.TimeoutExpired:
                code = 124
        obj = Path(name+'.olean')
        status = 'passed' if code==0 and obj.is_file() and obj.stat().st_size>0 else 'failed'
        state[name] = {'status':status,'exit':code,'command':command,'source_sha256':module['sha256']}
        if status=='passed':
            state[name]['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest()
    (out/'module-results.json').write_text(json.dumps(state,indent=2)+'\n')
if not all(row['status']=='passed' for row in state.values()):
    raise SystemExit(1)
with (out/'fresh-audit.txt').open('wb') as log:
    subprocess.run(['lean','-j1','-DwarningAsError=true','Audit.lean'],stdout=log,
                   stderr=subprocess.STDOUT,env=env,timeout=300,check=True)
