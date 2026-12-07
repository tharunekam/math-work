set -eu
g=$(cat /tmp/w77-total-gate-dir);cd "$g";mkdir -p total-bands
python3 - <<'PY'
import subprocess,time,datetime,json,os
from pathlib import Path
H=128000000000
for lo,B in [(1000000001,2000000000),(2000000001,4000000000),(4000000001,6000000000),(6000000001,8000000000),(8000000001,10000000000)]:
 cap=(B**3+210768)//(6*H*(H-3*B//2));s=Path('total-bands');print('starting',lo,B,cap,flush=True)
 for i in range(65,cap+1,80000):
  f=s/f'{lo}_{B}_{i}_{min(cap,i+79999)}';argv=['./total','--total','8782',str(lo),str(B),str(H),str(i),str(min(cap,i+79999))];now=time.time()
  with f.with_suffix('.log').open('w') as out:r=subprocess.run(['nice','-n','14']+argv,stdout=out,stderr=subprocess.STDOUT)
  md=dict(argv=argv,exit=r.returncode,seconds=time.time()-now,finished=datetime.datetime.now(datetime.timezone.utc).isoformat());f.with_suffix('.json').write_text(json.dumps(md));assert r.returncode==0;out=f.with_suffix('.log').read_text().lower()
  if 'witness' in out and 'witnesses=0' not in out and 'witnesses 0' not in out and 'witnesses= 0' not in out:print(out[-600:],flush=True)
 print('finished',lo,B,flush=True)
PY