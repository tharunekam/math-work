from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
def validate(s):
 t=s.split()
 if len(t)!=6:raise ValueError(t)
 sy,d,j,n,m,b=map(int,t)
 if sy not in (1,2) or not(0<=j<2**d) or n not in (2048,4096):raise ValueError(t)
 return sy,d,j,n,m,b
jobs=[validate(s) for s in Path('dense_right_arc_join_leaves.txt').read_text().splitlines()]
for sy in (1,2):
 intervals=sorted((j*(2**(20-d)),(j+1)*2**(20-d)) for s,d,j,n,m,b in jobs if s==sy)
 if intervals[0][0]!=0 or intervals[-1][1]!=2**20 or any(a[1]!=b[0] for a,b in zip(intervals,intervals[1:])):raise RuntimeError('bad cover')
def run(job):
 p=subprocess.run(['./dense_right_arc_join2','box',*map(str,job)],capture_output=True,text=True)
 return job,p.returncode,p.stdout.strip()
with ThreadPoolExecutor(4) as t,open('dense_right_arc_join_final_receipt.log','w',buffering=1) as log:
 for job,rc,msg in t.map(run,jobs):
  print(*job,rc,msg,file=log)
  if rc:raise RuntimeError((job,rc,msg))
seq=sorted(jobs,key=lambda t:(t[0],(1 if t[0]==1 else -1)*t[2]*2**(20-t[1])))
p=subprocess.run(['./dense_right_arc_join2','link'],input=''.join(f'{s} {d} {j}\n' for s,d,j,*_ in seq),text=True,check=True,capture_output=True)
print('Exact cover of',len(jobs),'cells.',p.stdout.strip())
