"""Rebuild both cofactor arguments against pinned Mathlib and the original R1 declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time

# Python -I ignores PYTHONUTF8/PYTHONIOENCODING on Windows.
sys.stdout.reconfigure(encoding='utf-8')
sys.stderr.reconfigure(encoding='utf-8')

root = Path(__file__).resolve().parent
stage = Path(sys.argv[1]).resolve()
stage.mkdir(parents=True, exist_ok=True)
manifest = json.loads((root/'compact-manifest.json').read_text(encoding='utf-8'))
archive = root/'compact-sources.tar.gz'
def sha(data):
    return hashlib.sha256(data).hexdigest()
if sha(archive.read_bytes()) != manifest['sha256']:
    raise ValueError('Source archive SHA-256 mismatch')
with tarfile.open(archive,'r:gz') as tar:
    if tar.getnames() != list(manifest['sources']):
        raise ValueError('Source list differs')
    for entry in tar:
        name = Path(entry.name)
        if not entry.isfile() or name.is_absolute() or '..' in name.parts:
            raise ValueError(entry.name)
        data = tar.extractfile(entry).read()
        if sha(data) != manifest['sources'][entry.name]:
            raise ValueError(entry.name)
        (stage/name).parent.mkdir(parents=True,exist_ok=True)
        (stage/name).write_bytes(data)
lake = Path.cwd().resolve()
env = dict(os.environ)
paths = [str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x]
env['LEAN_PATH'] = os.pathsep.join([str(stage),*paths])
receipt = {'source_commit':env.get('GITHUB_SHA'), 'sources':manifest['sources'], 'checks':[]}
def run(cmd, cwd=stage):
    started=time.monotonic()
    result = subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,encoding='utf-8')
    record = dict(argv=cmd,exit=result.returncode,stdout=result.stdout,stderr=result.stderr,seconds=round(time.monotonic()-started,3))
    receipt['checks'].append(record)
    (stage/'compact-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
    print(' '.join(cmd),str(result.returncode),flush=True)
    if result.stdout or result.stderr: print(result.stdout,result.stderr,flush=True)
    result.check_returncode()
    return result.stdout.strip()
if manifest['lean_commit'] not in run(['lean','--version']):
    raise ValueError('Wrong Lean release')
for folder,key in [(lake,'formal_commit'),(lake/'.lake/packages/mathlib','mathlib_commit')]:
    if run(['git','rev-parse','HEAD'],folder)!=manifest[key]:
        raise ValueError('Unexpected '+key)
for src in manifest['sources']:
    run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',src[:-5]+'.olean',src])
audited={}
for line in receipt['checks'][-1]['stdout'].splitlines():
    match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    if not match:
        raise ValueError('Unexpected named axiom output: '+line)
    axioms=set((match[2] or '').split(', '))-{''}
    if axioms-{'propext','Classical.choice','Quot.sound'}:
        raise ValueError(line)
    audited[match[1]]=sorted(axioms)
if set(audited)!=set(manifest['public_theorems']):
    raise ValueError('Missing named theorem audit')
receipt['axioms']=audited
for src in manifest['sources']:
    module=src[:-5].replace('/','.').replace('.1052','.«1052»')
    run(['leanchecker','--verbose',module])
