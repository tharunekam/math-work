"""Check one generated module, saving the precise command, source hash, outputs, version and kernel receipt."""
from pathlib import Path
import os,sys,time,hashlib,json,subprocess,resource
work,lean=map(lambda x:Path(x).resolve(),sys.argv[1:3]);name=sys.argv[3];dest=work/(name+'.json');obj=work/(name+'.olean')
if obj.exists():obj.unlink()
cmd=[str(lean),'-j1','-DElab.async=false','-s','131072','-o',obj.name,name+'.lean']
t=time.monotonic();r=subprocess.run(cmd,cwd=work,env=dict(os.environ,LEAN_PATH=str(work)+(':'+os.environ['LEAN_PATH'] if os.environ.get('LEAN_PATH') else '')),capture_output=True,text=True)
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={'command':cmd,'version':subprocess.check_output([str(lean),'--version'],text=True).strip(),'exit':r.returncode,'elapsed_seconds':round(time.monotonic()-t,3),'peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'source_sha256':h(work/(name+'.lean')),'stdout':r.stdout,'stderr':r.stderr,'olean_sha256':h(obj) if obj.exists() else None}
dest.write_text(json.dumps(record,indent=2)+'\n');print(name,record['elapsed_seconds'],r.returncode,(r.stdout+r.stderr)[:340],flush=True)
if r.returncode or 'warning:' in r.stdout or 'sorryAx' in r.stdout or 'error:' in r.stdout:raise SystemExit(1)
