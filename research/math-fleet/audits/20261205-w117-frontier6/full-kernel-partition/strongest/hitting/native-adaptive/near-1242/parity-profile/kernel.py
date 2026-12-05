"""Compile the three exact guarded claims and bind their canonical sources and actual Lean objects."""
from pathlib import Path
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

root = Path(sys.argv[1]).resolve()
formal = Path('formal').resolve()
out = Path('receipts').resolve()
out.mkdir(exist_ok=True)
packet = Path(__file__).resolve().parent
source = root/'full-kernel-partition/strongest/historical-six'
sha = lambda b: hashlib.sha256(b).hexdigest()
git = lambda b: hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip';assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
with zipfile.ZipFile(base)as z:
 hs={n:h for h,n in (l.split()for l in z.read('sources.sha256').decode().splitlines())}
 with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
  for name in ['KernelBridge','ResidualCases']:
   f=name+'.lean';b=t.extractfile(f).read();assert sha(b)==hs[f];(formal/f).write_bytes(b)

for name, src, expected in [
    ('SparseCore',Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/sparse/SparseCore.lean'),'94666ac0de86f0ab4f2d7792bf06d1576c9db661'),
    ('CaseTree',source/'CaseTree.lean','076515e97807e4096ee64b1d327701cab92ebe57'),
    ('HistoricalCover',source/'HistoricalCover.lean','858730a9e0d947ca88c10b054d97980925d7640e'),
]:
    data=src.read_bytes()
    assert git(data)==expected
    (formal/(name+'.lean')).write_bytes(data)
shutil.copyfile(packet/'Parity1242.lean',formal/'Parity1242.lean')
mods=['KernelBridge','ResidualCases','SparseCore','CaseTree','HistoricalCover','Parity1242']
expected=['Green17Bridge.Parity1242.'+n for n in ('blue207','red241_or_red243','blue245')]
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}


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

for name in mods:
    record,found=check(name)
    with (out/'steps.jsonl').open('a') as handle:
        handle.write(json.dumps(record)+'\n')
    decls.update(found)
    for ext in ('lean','olean'):
        file=formal/(name+'.'+ext)
        objects[file.name]=sha(file.read_bytes())
assert all(name in decls for name in expected)
archive=out/'source-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4) as tar:
    for name in objects:
        tar.add(formal/name,arcname=name)
data=dict(case=1242,source_head=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],
          formal=fc,mathlib=ml,lean=version,source_object_sha256=objects,
          shapes=[207,[241,243],245],decls={n:decls[n] for n in expected},
          archive_sha256=sha(archive.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(data,indent=2)+'\n')
print('Verified original case1242 parity constraints',expected,flush=True)
