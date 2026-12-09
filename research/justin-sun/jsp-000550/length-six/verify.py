"""Fast independent reproduction from this research PR's own archived sources."""
from pathlib import Path
import hashlib,json,subprocess,tempfile,tarfile,sys,os,math
D=Path(__file__).resolve().parent
def run(w,py,out):
 r=subprocess.run([sys.executable,py],cwd=w,capture_output=True,check=True,env=dict(os.environ,PYTHONINTMAXSTRDIGITS='0'))
 assert not r.stderr and r.stdout==(w/out).read_bytes()
 return json.loads(r.stdout)
with tempfile.TemporaryDirectory() as t:
 b=Path(t);r=json.loads((D/'archive.json').read_text());p=D/r['file']
 assert hashlib.sha256(p.read_bytes()).hexdigest()==r['sha256']
 with tarfile.open(p) as tar:
  assert all(y.isfile() and '..' not in Path(y.name).parts and not Path(y.name).is_absolute() for y in tar)
  tar.extractall(b,filter='data')
 models=run(b/'search2/length6-arch','replay.py','verified.json')
 assert len(models)==4
 out=run(b/'root/six-final','classify_six.py','complete.json')
 others=run(b/'search2/length6-independent','enumerate.py','solutions.json')
 points=sorted(tuple(p) for row in out for p in row['doubled_centers'])
 otherpts=sorted(tuple(p['doubled_centers']) for row in others for p in row['solutions'])
 assert points==otherpts==[(13,15),(17,19),(33,37)]
 for u,v in points:
  n,m=(u-7)//2,(v-7)//2;a,b=range(n+1,n+7),range(m+1,m+7)
  z=math.lcm(*a);assert z==math.lcm(*b) and m-n<6
  print(f'{a.start}-{a.stop-1} and {b.start}-{b.stop-1}: LCM {z}')
 print('Verified eight exact integer lattices and both exhaustive terminal enumerations.')
