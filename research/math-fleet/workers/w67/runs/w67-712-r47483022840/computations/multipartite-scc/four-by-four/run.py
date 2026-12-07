from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
from pathlib import Path
import json,subprocess,sys,os,time,errno
p=Path(__file__).resolve().parent;K=int(sys.argv[1]);jobs=int(sys.argv[2]);parts=p/f'parts-{K}';parts.mkdir(exist_ok=True)
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
source=blob(p/'check.cpp');roster=blob(p/'types.txt');binary=sha256((p/'check').read_bytes()).hexdigest()
def work(t):
 dst=parts/(str(t['code'])+'.json')
 if dst.exists():
  v=json.loads(dst.read_bytes())
  if v['source']==source and v['roster']==roster and v['exit_status']==0:return
 cmd=list(map(str,[p/'check',p/'types.txt',t['code'],K,16]));r=subprocess.run(cmd,capture_output=True,text=True)
 v=dict(source=source,roster=roster,binary_sha256=binary,command=cmd,stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode)
 if r.returncode==0:
  code,k,n,nodes,bern,small,splits,polars,depth=map(int,r.stdout.split())
  assert(code,k,n)==(t['code'],K,147456) and nodes==n+2*splits==bern+small+splits and depth<=16
 print(json.dumps(v),flush=True)
 f=dst.with_suffix('.tmp')
 while True:
  try:
   f.write_text(json.dumps(v)+'\n');os.replace(f,dst);break
  except OSError as error:
   if error.errno!=errno.ENOSPC:raise
   time.sleep(15)
with ThreadPoolExecutor(max_workers=jobs)as pool:list(pool.map(work,json.loads((p/'types.json').read_bytes())['types']))
