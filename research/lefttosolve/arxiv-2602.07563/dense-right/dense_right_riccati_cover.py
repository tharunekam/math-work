from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from collections import deque
from fractions import Fraction as F
import subprocess
runs=[(F(27,32),F(29,32),2048,4096,8,1),(F(29,32),F(15,16),4096,4096,4,1.5),
      (F(15,16),F(61,64),8192,4096,2,2),(F(61,64),F(31,32),8192,8192,2,2),
      (F(31,32),F(125,128),16384,8192,2,2),(F(125,128),F(63,64),32768,8192,2,2)]
q=deque((d,j,n,l,b) for a,e,d,n,l,b in runs for j in range(int(a*d),int(e*d)))
def run(t):
 d,j,n,l,b=t
 p=subprocess.run(['./dense_right_riccati_canonical',*map(str,[n,d,j,1,l]),'.0009765625',str(b)],text=True,capture_output=True)
 return p.returncode,(p.stdout+p.stderr).strip()
with ThreadPoolExecutor(4) as ex,open('dense_right_riccati_cover.log','w',buffering=1) as log:
 work={};ok=[]
 while q or work:
  while q and len(work)<4:
   t=q.popleft();work[ex.submit(run,t)]=t
  complete,_=wait(work,return_when=FIRST_COMPLETED)
  for f in complete:
   t=work.pop(f);rc,msg=f.result();print(*t,rc,msg,file=log);d,j,n,l,b=t
   if not rc:ok.append((F(j,d),F(j+1,d)))
   elif rc==2 and d<=65536:
    if d>=32768 and n==8192:q.append((d,j,16384,l,b))
    else:q.extend([(2*d,2*j,n,l,b),(2*d,2*j+1,n,l,b)])
   else:raise RuntimeError((t,rc,msg))
 ok.sort();assert ok[0][0]==F(27,32) and ok[-1][1]==F(63,64) and all(p[1]==q[0] for p,q in zip(ok,ok[1:]))
 print(len(ok),'exact closed canonical Riccati cells passed at entropy debit 1/1024')
