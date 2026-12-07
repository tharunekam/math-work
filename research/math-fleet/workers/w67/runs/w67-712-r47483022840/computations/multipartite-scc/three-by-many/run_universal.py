from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1
from pathlib import Path
import subprocess,json,sys,os
d=Path(__file__).resolve().parent
K=int(sys.argv[1]);jobs=int(sys.argv[2]);dst=d/f'universal-{K}-parts';dst.mkdir(exist_ok=True)
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
source=blob(d/'universal.cpp')
def work(task):
 l,r=task;p=dst/f'{l}-{r:02d}.json'
 if p.exists():
  v=json.loads(p.read_text())
  if v['source']==source and v['exit_status']==0:return
 cmd=list(map(str,[d/'universal',K,16,l,r,r+4]));j=subprocess.run(cmd,capture_output=True,text=True)
 v=dict(source=source,command=cmd,exit_status=j.returncode,stdout=j.stdout,stderr=j.stderr)
 if not j.returncode:
  code,k,n,nodes,bern,short,splits,polars,depth=map(int,j.stdout.split())
  assert (code,k,n)==(126,K,2880) and nodes==n+2*splits and nodes==bern+short+splits and depth<=16
 f=p.with_suffix('.tmp');f.write_text(json.dumps(v)+'\n');os.replace(f,p)
 print(l,r,j.returncode,j.stdout.strip(),j.stderr.strip(),flush=True)
with ThreadPoolExecutor(max_workers=jobs)as pool:
 list(pool.map(work,[(l,r)for r in range(0,64,4)for l in range(8)]))
