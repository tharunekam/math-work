"""Check the complete thirty-premise implication for canonical historical guard 1242."""
from pathlib import Path
import base64
import gzip
import hashlib
import io
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

root=Path(sys.argv[1]).resolve()
mode=sys.argv[2];formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
packet=Path(__file__).resolve().parent
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800'
hist=root/'full-kernel-partition/strongest/historical-six'
original=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual').resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
formula=original/'inputs/formula.cnf';roster=source.parent/'regional-first-four/canonical-roster.json'
assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729' and sha(roster.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
assert json.loads(roster.read_bytes())[1242]==[262,-249,-247,-251,-253,-255,-257,-259,-261,-263,-265,-267,-269,-271,-273,275]
proof=(packet/'Historical1242Coverage.lean').read_bytes()
assert sha(proof)=='0c88bb9ad36f1d451724bd621b0c26851de4c4f9ab1582e7ef79029fb3225f30'
(formal/'Historical1242Coverage.lean').write_bytes(proof)
base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip';assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
with zipfile.ZipFile(base)as z:
 hs={n:h for h,n in (l.split()for l in z.read('sources.sha256').decode().splitlines())}
 with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
  for name in ['KernelBridge','ResidualCases']:
   f=name+'.lean';b=t.extractfile(f).read();assert sha(b)==hs[f];(formal/f).write_bytes(b)

case=(hist/'CaseTree.lean').read_bytes(); assert git(case)=='076515e97807e4096ee64b1d327701cab92ebe57'; (formal/'CaseTree.lean').write_bytes(case)
sparse=(original/'sparse/SparseCore.lean').read_bytes();assert git(sparse)=='94666ac0de86f0ab4f2d7792bf06d1576c9db661';(formal/'SparseCore.lean').write_bytes(sparse)
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}

from concurrent.futures import ThreadPoolExecutor
def check(n):
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time')
    print('Checking',n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    found={}
    for line in log.splitlines():
        if " depends on axioms: [" in line:
            t,_,ax=line.partition(" depends on axioms: [");assert ax.endswith(']');ax=ax[:-1]
            assert set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'}
            found[t.strip().strip("'")]=ax
        elif line.endswith(' does not depend on any axioms'):found[line.removesuffix(' does not depend on any axioms').strip().strip("'")]=''
    return dict(module=n,command=cmd,exit=p.returncode,time=timer.read_text().strip(),stdout=log),found


records=[];names=['KernelBridge','ResidualCases','SparseCore','CaseTree','Historical1242Coverage']
for mod in names:
    result,found=check(mod);records.append(result);decls.update(found)
    for ext in ['lean','olean']:
        path=formal/(mod+'.'+ext);objects[path.name]=sha(path.read_bytes())
root_name='Green17Bridge.FullHistorical1242.fromAllThirty'
assert root_name in decls
with tarfile.open(out/'source-objects.tar.gz','w:gz',compresslevel=6) as tar:
    for file in objects: tar.add(formal/file,arcname=file)
summary=dict(theorem=root_name,actual_axioms=decls[root_name],source_heads={'formal':fc,'mathlib':ml},lean=version,steps=records,
    source_object_sha256=objects,archive_sha256=sha((out/'source-objects.tar.gz').read_bytes()),source_native_root='7750886b3c47649a59aaaa47067970a1877a8191',premises=30,checked_conclusion='ExcludesCube counterexampleCNF historicalGuard given all thirty historical third roots',whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(summary,indent=2)+'\n')
print('ORDINARY ORIGINAL TOP COVER',root_name,decls[root_name],flush=True)
