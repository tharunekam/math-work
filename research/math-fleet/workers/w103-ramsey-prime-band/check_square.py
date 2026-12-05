"""Recheck the prime-square graphRamsey extension after the original 21-theorem receipt."""
from pathlib import Path
from hashlib import sha256
import json,os,re,subprocess,sys,time
packet, mathlib, result=map(lambda s:Path(s).resolve(),sys.argv[1:])
core=json.loads((result/'verification.json').read_text())
assert core['verification']=='accepted' and len(core['checked_theorems'])==21
out=result/'square';out.mkdir()
src=out/'sources';src.mkdir()
objects=result/'objects'
rows=json.loads((packet/'square/sources.json').read_text())
roots=set()
for name,binding in rows.items():
 f=packet/'square'/(name+'.lean');data=f.read_bytes()
 assert sha256(data).hexdigest()==binding['sha256']
 (src/f.name).write_bytes(data)
 roots.update(re.findall(r'^\s*import (Mathlib\.[\w.]+|Archive\.[\w.]+)',data.decode(),re.M))
report={'verification':'incomplete','source_commit':core['candidate_head'],'compiler':core['compiler'],'mathlib':core['mathlib_base'],'sources':rows,'steps':{}}
def save(): (out/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
def command(name,args,cwd,env=None):
 start=time.monotonic();proc=subprocess.run(args,cwd=cwd,env=env,capture_output=True)
 data=proc.stdout+proc.stderr
 (out/(name+'.log')).write_bytes(data)
 report['steps'][name]={'exit':proc.returncode,'sha256':sha256(data).hexdigest(),'seconds':round(time.monotonic()-start,3)}
 save()
 if proc.returncode or b'sorryAx' in data or b"declaration uses 'sorry'" in data:
  report['verification']='failed at '+name;save();print(data.decode(errors='replace')[-13000:],flush=True);raise SystemExit(1)
save()
cache={x for x in roots if x.startswith('Mathlib.')}
for m in roots-cache:
 dep=mathlib/(m.replace('.','/')+'.lean')
 cache.update(re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import (Mathlib\.[\w.]+)',dep.read_text(),re.M))
command('cache',['lake','exe','cache','get',*(x.replace('.','/')+'.lean' for x in sorted(cache))],mathlib)
for mod in sorted(x for x in roots if x.startswith('Archive.')):command('archive-'+mod,['lake','build',mod],mathlib)
lean=subprocess.check_output(['elan','which','lean'],cwd=mathlib,text=True).strip()
paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=mathlib,text=True).strip().split(os.pathsep)
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(objects),*[str((mathlib/p).resolve()) for p in paths if p]])}
for name in rows:
 command(name,[lean,'-j1','-o',str(objects/(name+'.olean')),name+'.lean'],src,env)
 assert (objects/(name+'.olean')).stat().st_size>0
 report['steps'][name]['object_sha256']=sha256((objects/(name+'.olean')).read_bytes()).hexdigest();save()
names=[t for v in rows.values() for t in v['declarations']]
(src/'FreshSquare.lean').write_text('import SquarePlatformRamsey\n'+''.join('#print axioms '+t+'\n' for t in names))
command('fresh',[lean,'-j1','FreshSquare.lean'],src,env)
log=(out/'fresh.log').read_text()
actual={k:sorted(v.split(', ')) for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
assert set(actual)==set(names) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in actual.values())
report['verification']='accepted';report['theorems']=actual;save()
print('Verified all',len(actual),'square Ramsey declarations',flush=True)
