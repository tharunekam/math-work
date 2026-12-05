"""Prepare warning-clean submission bytes independently of the in-flight kernel experiments."""
from pathlib import Path
import json,hashlib,subprocess,shutil
p=Path('w138-split')
src=p/'package'
d=p/'clean'
(d/'proofs').mkdir(parents=True,exist_ok=True)
(d/'reductions').mkdir(exist_ok=True)
for name in ['tools','data']:
 if not (d/name).exists():(d/name).symlink_to((src/name).resolve(),target_is_directory=True)
for f in (src/'reductions').glob('*.lean'):
 if f.is_file() and not (d/'reductions'/f.name).exists(): (d/'reductions'/f.name).symlink_to(f.resolve())
documented = Path('w138-bridge-audit/documented')
new_reductions = [next((documented / variant / 'reductions').glob('*.lean')) for variant in ('measured', 'ft')]
for f in new_reductions:
 dest=d/'reductions'/f.name
 if dest.is_symlink():dest.unlink()
 shutil.copyfile(f,dest)
eligible=[x for name in ('MANIFEST','FT-MANIFEST') for x in json.loads((src/(name+'.json')).read_text()) if x['within_file_limit']]
main='proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1.lean'
eligible.append({'file':main})
out=[]
for x in eligible:
 f=x['file'];before=(src/f).read_text()
 assert before.count('/- Finite sixteen-point certificate')==1 and before.count('simp_all <;> omega')==1
 content=before.replace('/- Finite sixteen-point certificate','/-! Finite sixteen-point certificate').replace('simp_all <;> omega','simp_all')
 (d/f).write_text(content)
for f in [d/x['file'] for x in eligible]+[d / 'reductions' / x.name for x in new_reductions]:
 rel=str(f.relative_to(d))
 b=f.read_bytes()
 r=subprocess.run(['python','-I','tools/lint.py',rel,'data/catalog.json'],cwd=d,stdout=subprocess.PIPE)
 lint=json.loads(r.stdout)
 assert r.returncode==0 and not lint['errors']
 out.append(dict(file=rel,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),blob=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),lint=lint['ok'],target=lint['target']))
 print(rel.split('.')[-2],len(b),flush=True)
(d/'manifest.json').write_text(json.dumps(out,indent=2)+'\n')
