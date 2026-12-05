"""Verify the three exact extension statements and their original-CNF consequences in Lean 4.33.1."""
from pathlib import Path
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import zipfile
formal=Path('formal').resolve();root=Path(sys.argv[1]).resolve();receipt=Path('receipts').resolve();receipt.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip'
assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
with zipfile.ZipFile(base)as z:
  h={k:v for v,k in (x.split()for x in z.read('sources.sha256').decode().splitlines())}
  with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
    for n in ['KernelBridge','ResidualCases']:
      s=n+'.lean';b=t.extractfile(s).read();assert sha(b)==h[s];(formal/s).write_bytes(b)
work=root/'full-kernel-partition/strongest/hitting'
with zipfile.ZipFile(work/'six-direct/case3/lean-sources.zip')as z:
  h=json.loads(z.read('verified-inputs.json'))['source_sha256']
  for n in ['PureCut','OriginalBridge']:
    s=n+'.lean';b=z.read(s);assert sha(b)==h[n];(formal/s).write_bytes(b)
basis=work/'native-adaptive/near-1443/ap256-six-75'
for n,h in {'APCore':'bd3640025ec469dc8e4767b496ea597fe4617ac0','APWindow':'7a34b51dc57beaa285db126afecf90d3841c37f9','APFromModel':'5e416a33ed02d99b5f6f96251aa2c92971936b02'}.items():
  b=(basis/(n+'.lean')).read_bytes();assert git(b)==h;(formal/(n+'.lean')).write_bytes(b)
(formal/'PairCover.lean').write_bytes((Path(__file__).parent/'PairCover.lean').read_bytes())
mods=['KernelBridge','ResidualCases','PureCut','OriginalBridge','APCore','APWindow','APFromModel','PairCover']
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()
ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
names=['exclude','original_excludes','no_two_right','no_three_left','attained259'];declarations={};observed={}
for n in mods:
  timer=receipt/(n+'.time');cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean']
  print('Ordinary Lean',n,flush=True)
  p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,text=True,capture_output=True)
  log=p.stdout+p.stderr;(receipt/(n+'.log')).write_text(log)
  with (receipt/'steps.jsonl').open('a')as out:out.write(json.dumps(dict(module=n,command=cmd,exit=p.returncode,time=timer.read_text().strip(),stdout=log))+'\n')
  if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-2400:]))
  if n=='PairCover':
    for line in log.splitlines():
      if ' depends on axioms: [' in line:
        name,_,ax=line.partition(' depends on axioms: [');ax=ax[:-1];name=name.strip().strip("'")
        assert set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'};declarations[name]=ax
      elif line.endswith(' does not depend on any axioms'):
        declarations[line.removesuffix(' does not depend on any axioms').strip().strip("'")]=''
  for e in ['lean','olean']:
    f=n+'.'+e;observed[f]=sha((formal/f).read_bytes())
assert all('Green17PairCover.'+n in declarations for n in names)
packet=receipt/'source-objects.tar.gz'
with tarfile.open(packet,'w:gz',compresslevel=5)as t:
  for filename in observed:t.add(formal/filename,arcname=filename)
doc=dict(head=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],lean=version,formal=fc,mathlib=ml,source_object_sha256=observed,archive_sha256=sha(packet.read_bytes()),axioms=declarations,original_placements=242,largest_attained_window=259,whole_H4_proved=False)
(receipt/'verified.json').write_text(json.dumps(doc,indent=2)+'\n');print('Genuine standard Lean extension and original consequences',names,flush=True)
