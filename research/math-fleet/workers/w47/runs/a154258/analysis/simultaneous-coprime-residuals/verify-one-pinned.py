"""Record an exact pinned Lean invocation and retain its checked interface."""

import datetime,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path

b=Path(sys.argv[1]).resolve();u=sys.argv[2];lean=Path(sys.argv[3]).resolve();os.chdir(b)
f=Path(u+'.lean');h=hashlib.sha256(f.read_bytes()).hexdigest();o=Path(u+'.olean')
cmd=[str(lean),'-j1','--root=.','-DautoImplicit=false','-o',o.name,f.name]
env=dict(os.environ)
t=time.monotonic()
r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
z={'command':cmd,'sourceSHA256':h,'exit':r.returncode,'stdout':r.stdout,'seconds':round(time.monotonic()-t,3),'peakKiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'completedUTC':datetime.datetime.now(datetime.timezone.utc).isoformat()}
assert h==hashlib.sha256(f.read_bytes()).hexdigest()
if r.returncode==0:
 assert o.stat().st_size>1000 and o.open('rb').read(5)==b'olean'
 assert not any(s in r.stdout for s in ['warning:','error:','sorryAx'])
 z.update({'oleanBytes':o.stat().st_size,'oleanSHA256':hashlib.sha256(o.read_bytes()).hexdigest()})
Path(u+('.receipt.json' if r.returncode==0 else '.failure.json')).write_text(json.dumps(z,indent=2)+'\n')
print(u,z['exit'],z['seconds'],r.stdout[:500],flush=True)
sys.exit(r.returncode)
