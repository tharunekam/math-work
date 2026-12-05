"""Run the ordinary Lean kernel on each frozen original six-red cut and its historical consequence."""
from pathlib import Path
import os,sys,hashlib,json,zipfile,io,tarfile,re,subprocess
d=Path(sys.argv[1]).resolve(); formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
base=d/'kernel-receipts/historical6-rTTTTT-47501172084.zip'
b=base.read_bytes();assert sha(b)=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
z=zipfile.ZipFile(io.BytesIO(b))
base_names=['KernelBridge','ResidualCases','SparseCore']
hashes={n:h for h,n in (l.split() for l in z.read('sources.sha256').decode().splitlines())}
with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz') as t:
 for n in base_names:
  f=n+'.lean';c=t.extractfile(f).read();assert sha(c)==hashes[f];(formal/f).write_bytes(c)
p=d/'full-kernel-partition/strongest';case=p/'hitting/six-direct/case3';z=zipfile.ZipFile(case/'lean-sources.zip');info=json.loads(z.read('verified-inputs.json'))
assert info==json.loads((case/'verified-inputs.json').read_bytes()) and info['ordered_nodes']==420106 and info['cut_count']==2479 and info['original_terminal_conflicts']==109154
assert info['guard']==[175,191,198,217,234,249] and info['raw_sha256']=='0526bd753e948691295044ef2402929a189949e9d650974ab674e50335214a10'
for n,h in info['source_sha256'].items():
 b=z.read(n+'.lean');assert sha(b)==h;(formal/(n+'.lean')).write_bytes(b)
r=p/'historical-six';rc=json.loads((r/'historical944-trace.json').read_bytes())
assert len(rc['reduced_guard'])==14 and len(rc['full_guard'])==43 and len(rc['hints'])==105
extra='F6Historical944';b=(r/(extra+'.lean')).read_bytes();assert sha(b)==rc['source_sha256'];(formal/(extra+'.lean')).write_bytes(b)
mods=base_names+info['modules']+[extra];assert len(set(mods))==len(mods)==249
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
formal_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()
mathlib_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert formal_rev=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib_rev=='0df444a360eaa60ab8c11dca51a86af692955474'
observed={};results=[]
for n in mods:
 command=['lean','-Dexponentiation.threshold=512','-j1','-o',n+'.olean',n+'.lean'];print('Lean '+n,flush=True)
 t=out/(n+'.time');p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(t),*command],cwd=formal,env=env,capture_output=True,text=True)
 text=p.stdout+p.stderr;(out/(n+'.log')).write_text(text)
 rec=dict(module=n,command=command,exit=p.returncode,time=t.read_text().strip(),stdout=text)
 with (out/'steps.jsonl').open('a') as f:f.write(json.dumps(rec)+'\n')
 if p.returncode or re.search(r'warning:|error:|sorryAx',text):raise RuntimeError((n,p.returncode,text[-1600:]))
 if n in ['MathFleetF6Six3Joined','MathFleetF6Six3Original',extra]:
  names=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
  assert names and all({i.strip() for i in ax.split(',')}<={'propext','Classical.choice','Quot.sound'} for _,ax in names),(n,text)
  if n==extra:assert [k.split('.')[-1] for k,_ in names]==['boundary_excluded','historical944_excluded']
 results.append(rec)
 for ext in ['lean','olean']:
  f=formal/(n+'.'+ext);observed[f.name]=sha(f.read_bytes())
bundle=out/'kernel-sources-and-objects.tar.gz'
with tarfile.open(bundle,'w:gz') as t:
 for n in observed:t.add(formal/n,arcname=n)
report=dict(source=os.environ['GITHUB_SHA'],lean=lean,formal=formal_rev,mathlib=mathlib_rev,modules=mods,hashes=observed,root=info,projection=rc,objects_sha256=sha(bundle.read_bytes()),axiom_logs={n:(out/(n+'.log')).read_text() for n in ['MathFleetF6Six3Joined','MathFleetF6Six3Original',extra]})
(out/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
