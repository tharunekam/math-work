from pathlib import Path
import sys,subprocess,json,shutil,time,hashlib
d=Path.cwd()
names=[f'EndpointRow{i:03d}' for i in [*range(7,26),*range(6),6]]
def accepted(n):
 f=d/(n+'.receipt.json')
 if not f.exists():return False
 r=json.loads(f.read_bytes());obj=d/(n+'.olean');z=d/(n+'.lean');raw=d/(n+'.log')
 return r['accepted'] and all(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==r[k] for p,k in [(obj,'olean_sha256'),(z,'source_sha256'),(raw,'stdout_sha256')])
for pass_no in range(3):
 for n in names:
  if accepted(n):continue
  f=d/(n+'.receipt.json')
  if f.exists():shutil.copyfile(f,d/(n+'.failed-'+str(time.time_ns())+'.json'))
  t=time.monotonic()
  with (d/(n+'.verifier.txt')).open('w') as out:
   code=subprocess.run([sys.executable,'-u','run-endpoint.py',n],cwd=d,stdout=out,stderr=subprocess.STDOUT).returncode
  ret=json.loads(f.read_bytes());print(n,ret['exit'],ret['accepted'],round(time.monotonic()-t,2),flush=True)
  if code and ret['exit'] not in (-9,137):raise SystemExit('diagnostics for '+n)
 if all(accepted(n) for n in names):break
if not all(accepted(n) for n in names):raise SystemExit('unresolved resource interruptions')
for n in ['EndpointPairNarrow','EndpointAnchorEquality','EndpointPair']:
 if not accepted(n):
  with (d/(n+'.verifier.txt')).open('w') as out:subprocess.run([sys.executable,'-u','run-endpoint.py',n],cwd=d,stdout=out,stderr=subprocess.STDOUT,check=True)
 print(n,'accepted',accepted(n),flush=True)
