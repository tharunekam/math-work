from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor
import subprocess
from pathlib import Path
rows=[]
for line in Path('dense_right_conditioned_shoot_cover.log').read_text().splitlines():
 f=line.split()
 if f[4:6]==['0','PASS']:
  n,D,a,b=map(int,f[:4]);rows.append((Fraction(a,D),Fraction(b,D),n,D,a,b))
rows.sort()
assert rows[0][0]==Fraction(27,32) and rows[-1][1]==Fraction(61,64)
def seam(pair):
 p,q=pair
 assert p[1]==q[0]
 cmd=['./dense_right_conditioned_shoot','join',*map(str,[p[2],p[3],p[5]-1,q[2],q[3],q[4]])]
 r=subprocess.run(cmd,capture_output=True,text=True);return r.returncode,r.stdout.strip()+r.stderr.strip()
with ThreadPoolExecutor(4) as ex,open('dense_right_conditioned_seams.log','w',buffering=1) as f:
 for rc,data in ex.map(seam,zip(rows,rows[1:])):
  print(rc,data,file=f)
  if rc:raise RuntimeError(data)
p=subprocess.run(['./dense_right_conditioned_anchor'],capture_output=True,text=True)
if p.returncode:raise RuntimeError(p.stdout+p.stderr)
print(len(rows),'blocks tiled and linked.',p.stdout.strip())
