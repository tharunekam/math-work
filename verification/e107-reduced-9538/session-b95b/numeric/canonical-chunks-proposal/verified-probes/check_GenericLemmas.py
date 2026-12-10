import json,hashlib,os,subprocess,time
from pathlib import Path
root=Path.cwd(); work=root/'verification/e107-reduced-9538/session-b95b/numeric/canonical-chunks-proposal'; runtime=root.parent/'lean-runtime/core-4.33.1'
env=dict(os.environ,PATH=str(runtime/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(work))
b=(work/'GenericLemmas.lean').read_bytes()
rec={'source_sha256':hashlib.sha256(b).hexdigest(),'source_bytes':len(b),'checks':[],'full_target_status':'UNVERIFIED'}
for cmd in [[str(runtime/'bin/lean'),'--root=.','-j1','-M1000','-DwarningAsError=true','-o','GenericLemmas.olean','GenericLemmas.lean'],[str(runtime/'bin/leanchecker'),'-v','GenericLemmas']]:
 t=time.monotonic();p=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True,timeout=60)
 rec['checks'].append({'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout,'stderr':p.stderr})
 if p.returncode:break
obj=work/'GenericLemmas.olean'
rec['accepted_generic_lemmas']=len(rec['checks'])==2 and all(x['exit_code']==0 for x in rec['checks']) and obj.is_file() and obj.stat().st_size>0
if obj.is_file():rec['object']={'bytes':obj.stat().st_size,'sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
print(json.dumps(rec))
