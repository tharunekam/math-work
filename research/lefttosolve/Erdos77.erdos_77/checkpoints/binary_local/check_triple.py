import hashlib,json,os,re,subprocess,sys,time
from datetime import datetime,timezone
from pathlib import Path
root=Path(__file__).resolve().parent
work=Path('/tmp/w16-triple-energy');work.mkdir(exist_ok=True)
mod=sys.argv[1] if len(sys.argv)>1 else 'RamseyTripleEnergy'
lean='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
env={**os.environ,'LD_PRELOAD':'/dev/shm/w47-singleton-runtime/libleanshared.so','LD_LIBRARY_PATH':'/dev/shm/w47-singleton-runtime','LEAN_PATH':str(work)+':/tmp/w138-lean-init-overlay'}
source=(root/(mod+'.lean')).read_bytes();(work/(mod+'.lean')).write_bytes(source)
cmd=[lean,'-j1','-M450','-DwarningAsError=true','--json','--root=.','-o',mod+'.olean',mod+'.lean']
version=subprocess.check_output([lean,'--version'],env=env,cwd=work,text=True).strip()
t=datetime.now(timezone.utc).isoformat();run=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=run.stdout;(root/(mod+'.log')).write_bytes(log)
rows=[json.loads(v) for v in log.splitlines() if v.startswith(b'{')];diagnostics=[v for v in rows if v['severity'] in ['error','warning']]
audits=[v['data'] for v in rows if 'axioms' in v['data']]
expected=re.findall(r'^#print axioms ([^\s]+)$',source.decode(),re.M)
permitted={'propext','Quot.sound','Classical.choice'}
actual={}
for line in audits:
    match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line,re.S)
    empty=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
    if match:
        actual[match[1]]={name.strip() for name in match[2].split(',')}
    elif empty:
        actual[empty[1]]=set()
ok=run.returncode==0 and not diagnostics and len(audits)==len(expected) and set(actual)==set(expected) and all(names<=permitted for names in actual.values())
h=lambda data:hashlib.sha256(data).hexdigest()
r=dict(accepted=ok,started=t,lean_version=version,command=cmd,cwd=str(work),environment={k:env[k] for k in ['LD_PRELOAD','LD_LIBRARY_PATH','LEAN_PATH']},source_sha256=h(source),compiler_exit=run.returncode,audits=audits,diagnostics=diagnostics,stdout_stderr=log.decode(),log_sha256=h(log))
if ok:r['olean_sha256']=h((work/(mod+'.olean')).read_bytes())
(root/(mod+'.receipt.json')).write_text(json.dumps(r,indent=2)+'\n')
print(mod,ok,run.returncode,len(audits),[v['data'][:150] for v in diagnostics],flush=True)
if not ok:raise SystemExit(1)
