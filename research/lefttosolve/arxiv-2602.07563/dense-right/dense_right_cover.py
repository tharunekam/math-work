from collections import deque
from concurrent.futures import FIRST_COMPLETED,ThreadPoolExecutor,wait
from pathlib import Path
import subprocess
N=2048
def run(t):
 s,d,l,z=t
 p=subprocess.run(['./dense_right_outer_cert','box',str(s),str(d),str(l),str(N),str(z)],capture_output=True,text=True)
 return p.returncode,(p.stdout+p.stderr).strip()
def main():
 q=deque((s,d,l,128) for s,d in ((0,5),(1,7),(2,8)) for l in range(2**d))
 leaves=[]
 with ThreadPoolExecutor(4) as pool,open('dense_right_cover.log','w',buffering=1) as log:
  active={}
  while q or active:
   while q and len(active)<4:
    t=q.popleft(); active[pool.submit(run,t)]=t
   done,_=wait(active,return_when=FIRST_COMPLETED)
   for f in done:
    t=active.pop(f);rc,msg=f.result();print(*t,rc,msg,file=log);s,d,l,z=t
    if rc==0:leaves.append(t)
    elif rc==2 and z<256:q.append((s,d,l,256))
    elif rc==2 and d<15:q.extend(((s,d+1,2*l,z),(s,d+1,2*l+1,z)))
    else:raise RuntimeError((t,rc,msg))
 for s in (0,1,2):
  iv=sorted((l*2**(20-d),(l+1)*2**(20-d)) for sy,d,l,z in leaves if sy==s)
  if iv[0][0]!=0 or iv[-1][1]!=2**20 or any(a[1]!=b[0] for a,b in zip(iv,iv[1:])):raise RuntimeError('tiling')
 top=sorted((t for t in leaves if t[0]==1),key=lambda t:t[2]*2**(20-t[1]))
 side=sorted((t for t in leaves if t[0]==2),key=lambda t:-t[2]*2**(20-t[1]))
 text=''.join(f'{s} {d} {l}\n' for s,d,l,z in top+side)
 p=subprocess.run(['./dense_right_outer_cert','link',str(N)],input=text,text=True,check=True,capture_output=True)
 print('Covered',len(leaves),'cells.',p.stdout.strip(),flush=True)
if __name__=='__main__':main()
