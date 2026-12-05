"""Authenticate one existing AP root, then compile the new signed original-CNF consequences."""
from pathlib import Path
import hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,time,zipfile
base=Path(sys.argv[1]).resolve(); n=int(sys.argv[2]);assert n in [256,257]
formal=Path('formal').resolve(); out=Path('receipts').resolve();out.mkdir(exist_ok=True)
root=base/'full-kernel-partition/strongest/hitting/centered-original'
sha=lambda b:hashlib.sha256(b).hexdigest()
pr=base/'kernel-receipts'/f'centered-{n}-47528811717.json'
auth=json.loads(pr.read_bytes())
archive=pr.with_suffix('.zip')
if archive.is_file():raw=archive.read_bytes()
else:
 parts=pr.with_name(pr.stem+'-parts')
 bits=[(parts/f['file']).read_bytes() for f in auth['parts']]
 assert all(sha(b)==f['sha256']for b,f in zip(bits,auth['parts']))
 raw=b''.join(bits)
assert sha(raw)==auth['archive_sha256'] and len(raw)==auth['archive_size']
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert not z.testzip()
 spec=json.loads(z.read('verified.json'));bundle=z.read('source-objects.tgz')
 assert sha(bundle)==spec['bundle_sha256']
 with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as t:
  for name,h in spec['sources_and_objects'].items():
   c=t.extractfile(name).read();assert sha(c)==h
   if name.endswith('.olean'):(formal/name).write_bytes(c)
oldroot=base/'kernel-receipts/historical6-rTTTTT-47501172084.zip'
assert sha(oldroot.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
with zipfile.ZipFile(oldroot) as z:
 with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz') as t:c=t.extractfile('KernelBridge.lean').read()
 assert sha(c)=='daa223a2482e4322965db46d8d1d45e60c103af6add3641444db49fa53a4098a';(formal/'KernelBridge.lean').write_bytes(c)
with zipfile.ZipFile(base/'full-kernel-partition/strongest/hitting/six-direct/case3/lean-sources.zip') as z:
 ref=json.loads(z.read('verified-inputs.json'))
 for name in ['PureCut','OriginalBridge']:
  c=z.read(name+'.lean');assert sha(c)==ref['source_sha256'][name];(formal/(name+'.lean')).write_bytes(c)
module=f'SignedWindow{n}'
for name in ['NegativeClause','APAppend',module]:shutil.copyfile(root/(name+'.lean'),formal/(name+'.lean'))
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
formal_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()
mathlib_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert formal_rev=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib_rev=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
res=[];dig={};mods=['KernelBridge','PureCut','OriginalBridge','NegativeClause','APAppend',module]
for m in mods:
 cmd=['lean','-Dexponentiation.threshold=512','-j1','-o',m+'.olean',m+'.lean'];print('Ordinary Lean '+m,flush=True)
 t=out/(m+'.time');p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(t),*cmd],cwd=formal,env=env,capture_output=True,text=True)
 log=p.stdout+p.stderr;(out/(m+'.log')).write_text(log)
 if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((m,p.returncode,log[-1600:]))
 res.append(dict(module=m,command=cmd,exit=p.returncode,time=t.read_text().strip(),stdout=log))
 for ext in ['lean','olean']:
  f=formal/(m+'.'+ext);dig[f.name]=sha(f.read_bytes())
proofs=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",res[-1]['stdout'])
assert {nm.split('.')[-1]for nm,_ in proofs}>={'signed','append_eval'} and all(set(ax.split(', '))<={'propext','Quot.sound','Classical.choice'}for _,ax in proofs)
bundle=out/'signed-original-sources-and-objects.tgz'
with tarfile.open(bundle,'w:gz',compresslevel=5)as t:
 for f in dig:t.add(formal/f,arcname=f)
rows=(root/f'rows-{n}.cnf').read_bytes()
assert len(rows.decode().splitlines())==2*(280-n)
(out/'literal-rows.cnf').write_bytes(rows)
report=dict(checkout=os.environ['GITHUB_SHA'],formal=formal_rev,mathlib=mathlib_rev,lean=lean,prior_artifact=auth['artifact'],prior_run=auth['workflow_run'],prior_archive_sha256=sha(raw),prior_root_object_sha256=spec['sources_and_objects']['APJoined.olean'],window=n,rows=2*(280-n),rows_sha256=sha(rows),source_objects=dig,steps=res,first_new_source_7_dimacs=[-263,-256,-243,-237,-220,-214,-205]if n==257 else None,bundle_sha256=sha(bundle.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
print('Verified direct original signed rows',n,report['rows'],flush=True)
