from pathlib import Path
import datetime as dt, hashlib,json,os,subprocess,sys,time
d=Path(__file__).resolve().parent; n=sys.argv[1]; base=d.parents[2]/'math-sess-0345-5911/registered'
bins=d.parents[2]/'math-0333/lean-4.33.1-linux/bin'
env=dict(os.environ,PATH=str(bins)+':'+os.environ['PATH'],LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(d)]+json.loads((base/'work/native-lake-path.json').read_bytes())))
r={'session':'sess-20261209-0445-5f75','module':n,'source_sha256':hashlib.sha256((d/(n+'.lean')).read_bytes()).hexdigest(),'compiler':subprocess.check_output([bins/'lean','--version'],text=True).strip(),'checks':[]}
for cmd in [['lean','-j1','-DwarningAsError=true','-DElab.async=false','-o',n+'.olean',n+'.lean'], ['leanchecker',n]]:
 t=time.monotonic(); began=dt.datetime.now(dt.timezone.utc).isoformat(); p=subprocess.run(cmd,env=env,cwd=d,capture_output=True,text=True)
 r['checks'].append(dict(command=cmd,started_utc=began,elapsed=round(time.monotonic()-t,3),exit=p.returncode,stdout=p.stdout,stderr=p.stderr))
 (d/(n+'.json')).write_text(json.dumps(r,indent=2)+'\n');print(n,p.returncode,p.stdout[:900],p.stderr[:150],flush=True)
 if p.returncode:sys.exit(p.returncode)
