from collections import deque
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import subprocess
def check(t):
 s,d,j,n,div,b=t
 p=subprocess.run(['./dense_right_extended_rect','box',*map(str,t)],capture_output=True,text=True)
 return p.returncode,(p.stdout+p.stderr).strip()
def main():
 q=deque((s,d,j,2048,128,0) for s,d in ((1,7),(2,8)) for j in range(2**d))
 ok=[]
 with ThreadPoolExecutor(5) as pool,open('dense_right_extended_rect_cover.log','w',buffering=1) as log:
  work={}
  while q or work:
   while q and len(work)<5:
    t=q.popleft();work[pool.submit(check,t)]=t
   done,_=wait(work,return_when=FIRST_COMPLETED)
   for f in done:
    t=work.pop(f);rc,msg=f.result();print(*t,rc,msg,file=log);s,d,j,n,m,b=t
    if not rc:ok.append(t)
    elif rc==2 and n==2048:q.append((s,d,j,4096,256,0))
    elif rc==2 and b==0:q.append((s,d,j,n,m,1))
    elif rc==2 and d<14:q.extend(((s,d+1,2*j,n,m,1),(s,d+1,2*j+1,n,m,1)))
    else:raise RuntimeError((t,rc,msg))
 for s in (1,2):
  iv=sorted((j*2**(20-d),(j+1)*2**(20-d)) for sy,d,j,*_ in ok if sy==s)
  assert iv[0][0]==0 and iv[-1][1]==2**20 and all(a[1]==b[0] for a,b in zip(iv,iv[1:]))
 seq=sorted(ok,key=lambda t:(t[0],(1 if t[0]==1 else -1)*t[2]*2**(20-t[1])))
 p=subprocess.run(['./dense_right_extended_rect','link'],input=''.join(f'{s} {d} {j}\n' for s,d,j,*_ in seq),text=True,capture_output=True,check=True)
 print('Covered',len(seq),'cells.',p.stdout.strip())
if __name__=='__main__':main()
