"""Check generated explicit propagation lemmas using Lean's kernel and archive every diagnostic."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
src=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
lean=os.environ['W250_LEAN'];env={**os.environ,'LEAN_PATH':str(out)+':'+os.environ['W250_CORE']}
manifest=json.loads((src/'manifest.json').read_text());names=manifest['modules']
sha=lambda b:hashlib.sha256(b).hexdigest()
def check(m):
    f=src/(m+'.lean');obj=out/(m+'.olean');log=out/(m+'.log');rf=out/(m+'.json')
    content=f.read_bytes();finger=sha(content)
    if rf.exists() and obj.exists():
        old=json.loads(rf.read_text())
        if old['accepted'] and old['source_sha256']==finger and old['olean_sha256']==sha(obj.read_bytes()):return
    cmd=[lean,'-j1','-M600','-DwarningAsError=true','--json','--root='+str(src),'-o',str(obj),str(f)]
    t=time.monotonic()
    for attempt in range(3):
        with log.open('wb') as fp:r=subprocess.run(cmd,env=env,stdout=fp,stderr=subprocess.STDOUT)
        if r.returncode!=-9:break
        time.sleep(4*(attempt+1))
    raw=log.read_bytes();msg=[json.loads(l) for l in raw.splitlines() if l.startswith(b'{')]
    errors=[v['data'] for v in msg if v['severity'] in ('error','warning')]
    final=[v['data'] for v in msg if v['data'].startswith("'W250Explicit.unsat'")]
    if m==names[-1] and not (len(final)==1 and (final[0]=="'W250Explicit.unsat' does not depend on any axioms" or final[0]=="'W250Explicit.unsat' depends on axioms: [propext]")):
        errors+=['missing expected final axiom audit',str(final)]
    ok=r.returncode==0 and not errors and obj.is_file()
    rec=dict(accepted=ok,exit_code=r.returncode,module=m,source_sha256=finger,command=cmd,seconds=round(time.monotonic()-t,3),log_sha256=sha(raw),diagnostics=errors,axioms=final,olean_sha256=sha(obj.read_bytes()) if ok else None)
    rf.write_text(json.dumps(rec,indent=2)+'\n');print(m,ok,r.returncode,rec['seconds'],str(errors[:1])[:250],flush=True)
    if not ok:raise ValueError(m)
check(names[0])
base=[m for m in names if m.startswith('W250Input') and m!='W250Inputs']
for m in base:check(m)
for m in names[1+len(base):]:check(m)
records=[json.loads((out/(m+'.json')).read_text()) for m in names]
report=dict(accepted=all(x['accepted'] for x in records),lean_version=subprocess.check_output([lean,'--version'],env=env,text=True).strip(),env={k:env[k] for k in ['LD_LIBRARY_PATH','LD_PRELOAD','LEAN_PATH'] if k in env},source_sha256=manifest['source_sha256'],modules=records,geometric_input_clauses=manifest['geometric_input_clauses'],learned_clauses=manifest['learned_clauses'],hint_references=manifest['used_hint_references'])
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
