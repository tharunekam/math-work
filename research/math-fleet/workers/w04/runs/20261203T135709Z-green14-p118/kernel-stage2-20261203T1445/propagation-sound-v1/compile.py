import datetime,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
build=Path(__file__).resolve().parent
base=build.parent
runtime=base.parent/'lean-runtime'
fc=runtime/'formal-conjectures'
lean=runtime/'lean-4.33.1-linux/bin/lean'
env=os.environ.copy()
raw=subprocess.check_output([str(lean.parent/'lake'),'env','printenv','LEAN_PATH'],cwd=fc,env=env,text=True).strip()
env['LEAN_PATH']=os.pathsep.join([str(build)]+[str((fc/p).resolve()) for p in raw.split(os.pathsep) if p])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for n in sys.argv[1:]:
 src=build/(n+'.lean')
 if n=='PropagationSound':src.write_bytes((base/src.name).read_bytes())
 start=time.monotonic()
 with (build/(n+'.log')).open('w') as f:
  cmd=[str(lean),'-o',n+'.olean',n+'.lean']
  p=subprocess.run(cmd,cwd=build,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=180)
 rec={'name':n,'completed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':sha(src),'exit':p.returncode,'elapsed_seconds':round(time.monotonic()-start,3),'max_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'log_sha256':sha(build/(n+'.log')),'argv':cmd}
 if not p.returncode:rec['olean_sha256']=sha(build/(n+'.olean'))
 (build/(n+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
 if p.returncode:raise SystemExit(p.returncode)
