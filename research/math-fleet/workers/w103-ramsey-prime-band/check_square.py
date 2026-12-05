"""Recheck the prime-square graphRamsey extension after the original 21-theorem receipt."""
from pathlib import Path
from hashlib import sha256
import json,os,re,subprocess,sys,time
packet, mathlib, result=map(lambda s:Path(s).resolve(),sys.argv[1:])
core=json.loads((result/'verification.json').read_text())
assert core['mathlib_base']=='0df444a360eaa60ab8c11dca51a86af692955474'
assert 'version 4.33.1' in core['compiler']
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in core['compiler']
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
  print(data.decode(errors='replace')[-13000:],flush=True);return False
 return True
save()
cache={x for x in roots if x.startswith('Mathlib.')}
for m in roots-cache:
 dep=mathlib/(m.replace('.','/')+'.lean')
 cache.update(re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import (Mathlib\.[\w.]+)',dep.read_text(),re.M))
assert command('cache',['lake','exe','cache','get',*(x.replace('.','/')+'.lean' for x in sorted(cache))],mathlib)
for mod in sorted(x for x in roots if x.startswith('Archive.')):assert command('archive-'+mod,['lake','build',mod],mathlib)
lean=subprocess.check_output(['elan','which','lean'],cwd=mathlib,text=True).strip()
paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=mathlib,text=True).strip().split(os.pathsep)
env={**os.environ,'LEAN_PATH':os.pathsep.join([str(objects),*[str((mathlib/p).resolve()) for p in paths if p]])}
report['modules']={}
report['theorems']={}
allowed={'propext','Classical.choice','Quot.sound'}
for name,row in rows.items():
 obj=objects/(name+'.olean')
 accepted=command(name,[lean,'-j1','-o',str(obj),name+'.lean'],src,env)
 if not accepted or not obj.exists():
  report['modules'][name]='compile failed';save();continue
 report['steps'][name]['object_sha256']=sha256(obj.read_bytes()).hexdigest()
 names=row['declarations']
 probe=src/('Fresh'+name+'.lean')
 probe.write_text('import '+name+'\n'+''.join('#check '+t+'\n#print axioms '+t+'\n' for t in names))
 key='fresh-'+name
 if not command(key,[lean,'-j1',probe.name],src,env):
  report['modules'][name]='fresh import failed';save();continue
 actual={k:sorted(s.strip() for s in v.split(',') if s.strip()) for k,v in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",(out/(key+'.log')).read_text())}
 if set(actual)!=set(names) or not all(set(v)<=allowed for v in actual.values()):
  report['modules'][name]='axiom audit failed';save();continue
 report['theorems'].update(actual);report['modules'][name]='accepted';save()
names={n for row in rows.values() for n in row['declarations']}
report['verification']='accepted' if all(v=='accepted' for v in report['modules'].values()) and set(report['theorems'])==names else 'partial'
save()
print(json.dumps({'verification':report['verification'],'modules':report['modules'],'theorems':list(report['theorems'])}),flush=True)
raise SystemExit(int(report['verification']!='accepted'))
