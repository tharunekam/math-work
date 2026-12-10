import os,json,hashlib,subprocess,time,resource
from pathlib import Path
root=Path.cwd(); proj=root/"verification/e107-reduced-9538/session-b95b/numeric/start-reader-projection"; proj.mkdir(parents=True,exist_ok=True)
runtime=root.parent/'lean-runtime/core-4.33.1'
env=dict(os.environ,PATH=str(runtime/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(proj))
rec={'session':'sess-20261210-0027-b95b','purpose':'Source-bound numerical case10 diagnostic; not a full-target acceptance','candidate_sha256':hashlib.sha256((proj/'candidate.lean').read_bytes()).hexdigest(),'checks':[]}
def run(cmd,cwd,timeout):
 t=time.monotonic()
 try:
  p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,timeout=timeout)
  item={'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout,'stderr':p.stderr}
 except subprocess.TimeoutExpired as e:
  item={'command':cmd,'exit_code':None,'timeout':True,'seconds':time.monotonic()-t,'stdout':(e.stdout or b'').decode(errors='replace') if isinstance(e.stdout,bytes) else e.stdout,'stderr':(e.stderr or b'').decode(errors='replace') if isinstance(e.stderr,bytes) else e.stderr}
 item['cumulative_children_peak_rss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
 rec['checks'].append(item)
 return item.get('exit_code')==0
ok=run(['/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin/node','verification/e107-reduced-9538/session-b95b/numeric/prepare_projection.mjs','verification/e107-reduced-9538/session-b95b/numeric/start-reader-projection/candidate.lean',str(proj)],root,30)
if ok:
 for name in ('NumericCore','NumericRows','TrieNumeric'):
  if not run([str(runtime/'bin/lean'),'--root=.','-j1','-M1000','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],proj,90):ok=False;break
  p=proj/(name+'.olean')
  if not p.exists() or p.stat().st_size==0:ok=False;rec['bad_object']=str(p);break
if ok: ok=run([str(runtime/'bin/lean'),'--root=.','-j1','-M1800','-DwarningAsError=true','-o','KernelCase10.olean','KernelCase10.lean'],proj,150)
if ok: ok=run([str(runtime/'bin/leanchecker'),'-v','KernelCase10'],proj,150)
rec['accepted_case10']=ok
rec['full_target_status']='UNVERIFIED'
rec['files']={p.name:{'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in proj.glob('*') if p.is_file() and p.suffix in ('.lean','.olean')}
(proj/'case10-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec))
