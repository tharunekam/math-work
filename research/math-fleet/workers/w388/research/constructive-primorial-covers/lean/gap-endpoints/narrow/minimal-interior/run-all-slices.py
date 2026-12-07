"""Verify the projected derivations one at a time, retaining exact raw output."""
from pathlib import Path
import hashlib,json,subprocess,sys,time
d=Path(__file__).parent
manifest=json.loads((d/'slices.json').read_bytes())
def passed(n):
 f=d/(n+'.receipt.json')
 if not f.exists():return False
 r=json.loads(f.read_bytes())
 if not r['accepted']:return False
 return all(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==r[k]
            for p,k in [(d/(n+'.olean'),'olean_sha256'),(d/(n+'.log'),'stdout_sha256'),(d/(n+'.lean'),'source_sha256')])
def check(n):
 out=d/(n+'.verifier.txt')
 with out.open('w') as stream:
  result=subprocess.run([sys.executable,'-u',str(d/'run-kernel.py'),n],cwd=d,stdout=stream,stderr=subprocess.STDOUT)
 r=json.loads((d/(n+'.receipt.json')).read_bytes())
 print(n,r['exit'],r['accepted'],r['seconds'],flush=True)
 if result.returncode and r['exit'] not in (-9,137):raise RuntimeError(n+' returned diagnostics')
 return r['accepted']
for tries in range(3):
 for n in manifest['order'][:-1]:
  if not passed(n):check(n)
 if all(passed(n) for n in manifest['order'][:-1]):break
if not all(passed(n) for n in manifest['order'][:-1]):sys.exit(1)
for n in [manifest['order'][-1],'ExplicitEndpointGap']:
 for retry in range(3):
  if passed(n) or check(n):break
 if not passed(n):sys.exit(1)
