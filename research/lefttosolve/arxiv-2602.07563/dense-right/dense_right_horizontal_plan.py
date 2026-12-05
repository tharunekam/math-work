from collections import deque
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import subprocess,sys
choice=int(sys.argv[1])
def run(t):
 d,j,n,m=t
 p=subprocess.run(['./dense_right_horizontal','box',str(choice),*map(str,(d,j,n,m,1))],capture_output=True,text=True)
 return p.returncode,(p.stdout+p.stderr).strip()
with ThreadPoolExecutor(4) as pool,open('dense_right_horizontal_'+str(choice)+'.log','w',buffering=1) as log:
 q=deque((5,j,4096,256) for j in range(32)); work={};ok=[]
 while q or work:
  while len(work)<4 and q:
   t=q.popleft();work[pool.submit(run,t)]=t
  done,_=wait(work,return_when=FIRST_COMPLETED)
  for f in done:
   t=work.pop(f);rc,msg=f.result();print(*t,rc,msg,file=log);d,j,n,m=t
   if rc==0:ok.append(t)
   elif rc==2 and d<7:q.extend(((d+1,j*2,n,m),(d+1,j*2+1,n,m)))
   elif rc==2 and n<8192:q.append((d,j,8192,512))
   elif rc==2 and d<15:q.extend(((d+1,j*2,n,m),(d+1,j*2+1,n,m)))
   else:raise RuntimeError((t,rc,msg))
 print(len(ok),'successes')
