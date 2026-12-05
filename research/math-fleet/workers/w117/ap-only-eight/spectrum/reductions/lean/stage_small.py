"""Generate only new modular math from the pre-existing verified signed-prefix receipts."""
from pathlib import Path
from hashlib import sha256
import argparse,subprocess,json,zipfile
p=argparse.ArgumentParser()
p.add_argument('emitter',type=Path);p.add_argument('out',type=Path);p.add_argument('directories',type=Path,nargs='+');p.add_argument('--limit',type=int,default=256)
a=p.parse_args();d=a.out;d.mkdir(exist_ok=True,parents=True);num={};selections=[]
for folder in a.directories:
 for j in sorted(folder.glob('*.json')):
  if not j.stem.isdigit():continue
  m=json.loads(j.read_bytes());key=m['id']
  if m['exit']!=20 or m['checked']['nodes']>a.limit and key not in (259,89):continue
  assert key not in num
  subprocess.run(['python',str(a.emitter),str(folder),str(key),str(d)],check=True)
  n='W117Guard'+str(key);num[key]=n
  selections.append(dict(id=key,visits=m['checked']['nodes'],witness_sha256=m['raw_sha256'],source_sha256=sha256((d/(n+'.lean')).read_bytes()).hexdigest()))
compiled=[];keys=sorted(num)
for k in range(0,len(keys),10):
 group=keys[k:k+10];name='W117Small'+str(k//10)
 commons=['import SignedReplay\n'];bindings=['import SignedOriginal','import '+name,'']
 for i in group:
  src=(d/(num[i]+'.lean')).read_text();assert src.startswith('import SignedReplay\n')
  commons.append(src.split('\n',1)[1]);bindings.append(f'''namespace W117Guard{i}
theorem original (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False := by
  apply W117SignedReplay.originalGuard (reds := reds) (blues := blues) _ excluded f hf hr hb
  intro x hx
  have h : (reds ++ blues).all (fun y => decide (y < 278)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)
end W117Guard{i}
#print axioms W117Guard{i}.original
''')
  (d/(num[i]+'.lean')).unlink()
 (d/(name+'.lean')).write_text('\n'.join(commons));bind=name+'Original';(d/(bind+'.lean')).write_text('\n'.join(bindings));compiled.extend([name,bind])
r=dict(modules=compiled,selections=sorted(selections,key=lambda u:u['id']),sha256={q.name:sha256(q.read_bytes()).hexdigest() for q in sorted(d.glob('*.lean'))})
(d/'small-manifest.json').write_text(json.dumps(r,indent=2)+'\n')
with zipfile.ZipFile(d/'small-sources.zip','w',zipfile.ZIP_DEFLATED) as z:
 for q in [*sorted(d.glob('*.lean')),d/'small-manifest.json']:z.writestr(zipfile.ZipInfo(q.name,(1980,1,1,0,0,0)),q.read_bytes(),compress_type=zipfile.ZIP_DEFLATED)
print(len(keys),sum(v['visits'] for v in selections),sha256((d/'small-sources.zip').read_bytes()).hexdigest())
