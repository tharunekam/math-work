"""Compile helper modules in order, then re-import their proved declarations for an axiom audit."""
from hashlib import sha256
from pathlib import Path
import json,os,re,subprocess

root=Path.cwd();result=root/'result';request=json.loads((result/'inputs.json').read_bytes())['request'];formal=root/'formal';src=result/'sources';obj=result/'objects';obj.mkdir()
def run(args,cwd,name,env=None):
    process=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=2700)
    (result/(name+'.log')).write_bytes(process.stdout)
    (result/(name+'.json')).write_text(json.dumps({'command':list(map(str,args)),'exit':process.returncode,'log_sha256':sha256(process.stdout).hexdigest()},indent=2)+'\n')
    if process.returncode: print(process.stdout.decode(errors='replace')[-5000:])
    process.check_returncode()
    return process.stdout.decode()
run(['lake','build','OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R3'],formal,'canonical-import')
lean=subprocess.check_output(['elan','which','lean'],cwd=formal,text=True).strip()
paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip().split(os.pathsep)
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(obj),*[str((formal/p).resolve()) for p in paths if p]]))
for module in request['sources']:
    log=run([lean,'-j1','-M','4400','-DmaxRecDepth=32000','-o',str(obj/(module+'.olean')),module+'.lean'],src,module,env)
    if 'declaration uses \'sorry\'' in log:raise ValueError('incomplete helper')
assert request.get('declarations') and len(set(request['declarations']))==len(request['declarations'])
assert all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',name) for name in request['declarations'])
text=''.join('import '+m+'\n' for m in request['sources'])+''.join('#print axioms '+d+'\n' for d in request['declarations'])
(src/'FreshAudit.lean').write_text(text);log=run([lean,'-j1','FreshAudit.lean'],src,'fresh-import',env)
observed={}
for name in request['declarations']:
    m=re.search("'"+re.escape(name)+"' (?:depends on axioms: \\[([^\\]]*)\\]|does not depend on any axioms)",log)
    if not m:raise ValueError('missing declaration receipt '+name)
    used=[s.strip() for s in (m[1] or '').split(',') if s.strip()];assert set(used)<={'propext','Quot.sound','Classical.choice'};observed[name]=used
(result/'helper-verdict.json').write_text(json.dumps({'verdict':'accepted helpers','axioms':observed},indent=2)+'\n')
