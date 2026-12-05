"""Compile pinned dependencies and W66's repaired strict-coordinate proof."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

source = Path(__file__).resolve().parent
receipt = Path(os.environ['GITHUB_WORKSPACE']) / 'strict-results'
receipt.mkdir(exist_ok=True)
inputs = json.loads((source / 'source.json').read_text())
expected = {
    'OMAStatements/S_mo_121687.lean': inputs['statement_git_blob'],
    'Accepted.lean': inputs['accepted_proof_git_blob'],
}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def run(name, args):
    (receipt / (name + '.command.json')).write_text(json.dumps(args) + '\n')
    p = subprocess.run(args, capture_output=True)
    (receipt / (name + '.stdout')).write_bytes(p.stdout)
    (receipt / (name + '.stderr')).write_bytes(p.stderr)
    (receipt / (name + '.exit')).write_text(str(p.returncode) + '\n')
    print(name, p.returncode, flush=True)
    if p.returncode:
        print((p.stdout + p.stderr).decode(errors='replace')[-20000:], flush=True)
    return p

for path, git_oid in expected.items():
    data=Path(path).read_bytes()
    assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==git_oid, path

checks = {}
for name, args in {
    'lean-version':['lake','env','lean','--version'],
    'formal-revision':['git','rev-parse','HEAD'],
    'mathlib-revision':['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],
}.items():
    rs=run(name,args); assert rs.returncode==0; checks[name]=rs.stdout.decode().strip()
assert checks['formal-revision']==inputs['formal_conjectures_commit']
assert checks['mathlib-revision']==inputs['mathlib_commit']
assert checks['lean-version'].startswith('Lean (version '+inputs['lean']+',')
checks['worker_commit']=os.environ['GITHUB_SHA']
checks['upstream_commit']=inputs['upstream_commit']
checks['run']=os.environ['GITHUB_RUN_ID']
checks['sources']={}
for path in sorted((source/'lean').glob('*.lean')):
    data=path.read_bytes()
    assert not re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',data),path
    checks['sources'][path.name]=digest(data)
    shutil.copy2(path,path.name)
(receipt/'environment.json').write_text(json.dumps(checks,indent=2)+'\n')
status={}
for name, dependencies in (
    ('OMAStatements/S_mo_121687',()),('Accepted',('OMAStatements/S_mo_121687',)),
    ('Scalar',()),('Prefix',()),('Order',()),('Polar',()),
    ('Other',('Prefix','Polar','Scalar')),('First',('Prefix','Polar','Scalar')),
    ('Full',('Accepted','Other','First','Order')),('Exact',('Full',)),
):
    if any(status[d]!='passed' for d in dependencies):
        status[name]='skipped after dependency failure'; continue
    options=[] if name in ('Accepted','OMAStatements/S_mo_121687') else ['-DautoImplicit=false','-DwarningAsError=true']
    result=run(name.replace('/','_'),['lake','env','lean',*options,'-o',name+'.olean',name+'.lean'])
    status[name]='passed' if result.returncode==0 else 'failed'
    if name=='Exact' and result.returncode==0:
        literal=result.stdout.decode()
        m=re.search(r"'MO121687Supplement\.strict_coordinate' depends on axioms:\s*\[([^\]]*)\]",literal)
        if not m or set(re.findall(r'[\w.]+',m[1]))-{'propext','Classical.choice','Quot.sound'}:
            status[name]='unexpected axiom report'
(receipt/'verdict.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps(status),flush=True)
sys.exit(0 if all(v=='passed' for v in status.values()) else 1)
