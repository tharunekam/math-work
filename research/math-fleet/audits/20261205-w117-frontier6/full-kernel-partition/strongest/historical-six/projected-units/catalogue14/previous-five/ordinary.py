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
root=d/'full-kernel-partition/strongest/historical-six'
packet=root/'pure-835'
def git(raw):
 return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
for name,expected in [('CaseTree','076515e97807e4096ee64b1d327701cab92ebe57'),('HistoricalCover','858730a9e0d947ca88c10b054d97980925d7640e')]:
 raw=(root/(name+'.lean')).read_bytes();assert git(raw)==expected;(formal/(name+'.lean')).write_bytes(raw)
(formal/'F6DerivedCore.lean').write_bytes((packet/'F6DerivedCore.lean').read_bytes())
formula=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
target=root/'projected-units/catalogue14'
import gzip
part=int(sys.argv[2]);assert part in [8,9]
source=target/'previous-five'/('four-and-regional-three.json' if part==8 else 'case2038-projected.json.gz')
assert git(source.read_bytes())==('0d732cb788a151a99345874c47e5b24cd6a5eefc' if part==8 else '643c2563bed77736136997d65b657afb5816ff83')
table=out/'direct-source-slice.json'
raw=source.read_bytes();table.write_bytes(raw if part==8 else gzip.decompress(raw))
certificate=json.loads(table.read_bytes())
assert certificate['original_rows']==21602 and (certificate['step_count'],certificate['hints'],len(certificate['targets']))==((123,5429,7) if part==8 else (2503,52321,1))
verified=subprocess.check_output([sys.executable,str(target/'verify.py'),str(formula),str(root/'HistoricalCover.lean'),str(table)],text=True)
(out/'independent-positive-replay.json').write_text(verified)
generated=subprocess.check_output(['node',str(target/'tertiary/emit_ordinary.cjs'),str(formula),str(table),str(formal)],text=True)
(out/'replayed-and-generated.json').write_text(generated)
meta=json.loads(generated);mods=meta['modules'];assert len(set(mods))==len(mods)==7+(certificate['step_count']+31)//32
extra=meta['final_module']
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip())
formal_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip()
mathlib_rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert formal_rev=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib_rev=='0df444a360eaa60ab8c11dca51a86af692955474'
observed={};results=[]
for n in mods:
 command=['lean','-j1','-o',n+'.olean',n+'.lean'];print('Lean '+n,flush=True)
 t=out/(n+'.time');p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(t),*command],cwd=formal,env=env,capture_output=True,text=True)
 text=p.stdout+p.stderr;(out/(n+'.log')).write_text(text)
 rec=dict(module=n,command=command,exit=p.returncode,time=t.read_text().strip(),stdout=text)
 with (out/'steps.jsonl').open('a') as f:f.write(json.dumps(rec)+'\n')
 if p.returncode or re.search(r'warning:|error:|sorryAx',text):raise RuntimeError((n,p.returncode,text[-1600:]))
 if n==extra:
  axs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
  assert [key.rsplit('.',1)[-1] for key,_ in axs]==meta['explicit_canonical_theorems'] and len(axs)==len(certificate['targets'])
  assert all({ax.strip() for ax in items.split(',')}<={'propext','Classical.choice','Quot.sound'} for _,items in axs)
 results.append(rec)
 for ext in ['lean','olean']:
  f=formal/(n+'.'+ext);observed[f.name]=sha(f.read_bytes())
bundle=out/'kernel-sources-and-objects.tar.gz'
with tarfile.open(bundle,'w:gz') as t:
 for n in observed:t.add(formal/n,arcname=n)
report=dict(source=os.environ['GITHUB_SHA'],shard=part,source_packet_git=git(source.read_bytes()),lean=lean,formal=formal_rev,mathlib=mathlib_rev,modules=mods,hashes=observed,projection=meta,whole_H4_proved=False,objects_sha256=sha(bundle.read_bytes()),axiom_logs={n:(out/(n+'.log')).read_text() for n in [extra]})
(out/'verified.json').write_text(json.dumps(report,indent=2)+'\n')
