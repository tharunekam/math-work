from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess
runs=[(2048,8192,61*8192//64,31*8192//32),(4096,16384,31*16384//32,125*16384//128),(4096,32768,125*32768//128,63*32768//64)]
starts=[(n,d,j,min(j+16,b)) for n,d,a,b in runs for j in range(a,b,16)]
def batch(start):
 q=[start];ok=[];out=[]
 while q:
  n,d,a,b=q.pop()
  c=subprocess.run(['./dense_right_graded_shoot',*map(str,(n,d,a,b))],text=True,capture_output=True)
  msg=(c.stdout+c.stderr).strip();out.append((n,d,a,b,c.returncode,msg))
  if c.returncode==0:ok.append((n,d,a,b))
  elif c.returncode==2 and b-a>1:
   m=(a+b)//2;q.extend(((n,d,m,b),(n,d,a,m)))
  elif c.returncode==2 and d<131072:q.append((8192,2*d,2*a,2*b))
  else:return False,out,ok
 return True,out,ok
with ThreadPoolExecutor(3) as ex,open('dense_right_graded_shoot_cover.log','w',buffering=1) as f:
 ok=[]
 for fut in as_completed([ex.submit(batch,s) for s in starts]):
  yes,log,leaves=fut.result()
  for row in log:print(*row,file=f)
  if not yes:raise RuntimeError(log[-1])
  ok.extend(leaves)
 print(len(ok),'blocks passed',flush=True)
