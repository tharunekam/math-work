from collections import deque
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import subprocess
def run(t):
 d,j,n,m=t
 p=subprocess.run(['./dense_right_forward_shoot_arc','box','2',str(d),str(j),str(n),str(m),'1'],capture_output=True,text=True)
 return p.returncode,(p.stdout+p.stderr).strip()
def main():
 q=deque((6,j,2048,128) for j in range(64))
 ok=[]
 with ThreadPoolExecutor(4) as pool,open('dense_right_forward_shoot_arc_cover.log','w',buffering=1) as log:
  work={}
  while q or work:
   while q and len(work)<4:
    t=q.popleft();work[pool.submit(run,t)]=t
   done,_=wait(work,return_when=FIRST_COMPLETED)
   for f in done:
    t=work.pop(f);rc,msg=f.result();print(*t,rc,msg,file=log)
    d,j,n,m=t
    if not rc:ok.append(t)
    elif rc==2 and n<4096:q.append((d,j,4096,256))
    elif rc==2 and d<9:q.extend(((d+1,2*j,n,m),(d+1,2*j+1,n,m)))
    elif rc==2 and n<8192:q.append((d,j,8192,512))
    elif rc==2 and d<15:q.extend(((d+1,2*j,n,m),(d+1,2*j+1,n,m)))
    else:raise RuntimeError((t,rc,msg))
 iv=sorted((j*2**(20-d),(j+1)*2**(20-d),d,j) for d,j,n,m in ok)
 assert iv[0][0]==0 and iv[-1][1]==2**20 and all(a[1]==b[0] for a,b in zip(iv,iv[1:]))
 seq=''.join(f'2 {d} {j}\n' for l,h,d,j in iv)
 p=subprocess.run(['./dense_right_forward_shoot_arc','link'],input=seq,text=True,capture_output=True,check=True)
 print('Exact shooting arc cover',len(iv),'cells.',p.stdout.strip())
if __name__=='__main__':main()
