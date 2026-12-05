import hashlib,json,os,re,resource,subprocess,time
from pathlib import Path
home=Path(__file__).resolve().parent
name='BinaryAntipodalCliques'
exe='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
deps='/tmp/oma-w16-induced'
env={**os.environ,'LEAN_PATH':':'.join([str(home),deps,deps+'/frozen-out/olean','/tmp/oma-w16-binary/core-overlay']),'LD_LIBRARY_PATH':'/tmp/oma-w16-binary/resident','LD_PRELOAD':'/tmp/oma-w16-binary/resident/libleanshared.so'}
cmd=[exe,'-j1','-M450','-DwarningAsError=true','--json','--root=.','-o',name+'.olean',name+'.lean']
start=time.monotonic();log=home/(name+'.log')
with log.open('wb') as f:r=subprocess.run(cmd,cwd=home,env=env,stdout=f,stderr=subprocess.STDOUT)
raw=log.read_bytes(); rows=[json.loads(s) for s in raw.splitlines() if s.startswith(b'{')];errors=[v['data'] for v in rows if v['severity'] in ('warning','error')]
audits={}
for v in rows:
    match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",v['data'],re.S)
    if match:audits[match[1]]=match[2].split(', ')
    empty=re.fullmatch(r"'([^']+)' does not depend on any axioms",v['data'])
    if empty:audits[empty[1]]=[]
source=(home/(name+'.lean')).read_bytes();expected=re.findall(r'^#print axioms (\S+)$',source.decode(),re.M)
sha=lambda v:hashlib.sha256(v).hexdigest()
ok=r.returncode==0 and not errors and set(expected)==set(audits) and all(set(v)<={'propext','Quot.sound','Classical.choice'} for v in audits.values())
rec=dict(accepted=ok,exit_code=r.returncode,command=cmd,env={k:env[k] for k in ['LD_PRELOAD','LD_LIBRARY_PATH','LEAN_PATH']},elapsed_seconds=time.monotonic()-start,peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,source_sha256=sha(source),log_sha256=sha(raw),stdout_stderr=raw.decode(),axioms=audits,errors=errors)
if ok:rec['olean_sha256']=sha((home/(name+'.olean')).read_bytes())
(home/(name+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n');print(r.returncode,rec['peak_rss_kib'],len(audits),errors[:3],flush=True)
if not ok:raise SystemExit(1)
