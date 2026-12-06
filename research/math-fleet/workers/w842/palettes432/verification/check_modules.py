"""Compile each module under the pinned Lean environment and retain diagnostics."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

out = Path('/out')
logs = out/'modules'
logs.mkdir(exist_ok=True)
# Lake compiled the canonical namespace modules under its library output.
# Put that directory ahead of the source-only OMA namespace folders at cwd.
formal = Path.cwd()
canonical_lean = formal / '.lake' / 'build' / 'lib' / 'lean'
canonical_modules = (
    'OMAStatements.S_opg_exact_colorings_of_graphs',
    'OMAReductions.R_opg_exact_colorings_of_graphs_R2',
    'OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1',
)
canonical_objects = {}
for name in canonical_modules:
    artifact = canonical_lean.joinpath(*name.split('.')).with_suffix('.olean')
    if not artifact.is_file() or artifact.stat().st_size == 0:
        raise RuntimeError('Missing built canonical object: ' + str(artifact))
    canonical_objects[name] = {
        'path': str(artifact), 'bytes': artifact.stat().st_size,
        'sha256': hashlib.sha256(artifact.read_bytes()).hexdigest(),
    }
paths = [str(canonical_lean), str(formal), *filter(None, os.environ.get('LEAN_PATH', '').split(os.pathsep))]
env = {**os.environ, 'LEAN_PATH': os.pathsep.join(dict.fromkeys(paths))}
(out/'canonical-objects.json').write_text(json.dumps(canonical_objects, indent=2)+'\n')
probe = formal / 'CanonicalImports.lean'
probe.write_text(''.join('import '+name+'\n' for name in canonical_modules))
(out/'CanonicalImports.lean').write_bytes(probe.read_bytes())
with (out/'canonical-import.log').open('wb') as log:
    proc = subprocess.run(['lean', '-j1', '--json', '-DwarningAsError=true', probe.name],
                          env=env, stdout=log, stderr=subprocess.STDOUT, timeout=120)
if proc.returncode:
    raise RuntimeError('The pinned canonical objects failed the import probe')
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
