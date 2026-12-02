import argparse, os, subprocess, time, json, hashlib
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--dep-path',required=True);p.add_argument('--memory',type=int,default=3072);a=p.parse_args()
r=Path(__file__).resolve().parent;b=r/'build';b.mkdir(exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(b)+os.pathsep+a.dep_path
names=json.loads((r/'STATUS.json').read_text())['build_order']
for n in names:
 src=r/'sources'/(n+'.lean');start=time.monotonic()
 q=subprocess.run([a.lean,'-j1','--memory='+str(a.memory),'-DElab.async=false','-DautoImplicit=false','-R',str(r/'sources'),'-o',str(b/(n+'.olean')),str(src)],env=env,capture_output=True,text=True,timeout=1200)
 (b/(n+'.stdout')).write_text(q.stdout+q.stderr)
 rec={'name':n,'exit_code':q.returncode,'seconds':time.monotonic()-start,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
 (b/(n+'.json')).write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
 if q.returncode:raise SystemExit(q.stdout+q.stderr)
 if 'sorryAx' in q.stdout or 'Lean.ofReduceBool' in q.stdout:raise SystemExit('Unexpected axiom: inspect build log')
print('Source maxima1..33 checked. Remaining widths34..61 are an explicit unsolved hypothesis.')
