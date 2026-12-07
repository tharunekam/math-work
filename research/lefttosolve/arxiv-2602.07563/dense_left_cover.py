"""Check a dyadic cover of the left half disk boundary using the compiled verifier."""
from collections import deque
from concurrent.futures import FIRST_COMPLETED,ThreadPoolExecutor,wait
import sys
import subprocess

def verify(task):
    s,d,l,N,D=task
    result=subprocess.run(["./dense_left_outer_cert","box",*map(str,task)],capture_output=True,text=True)
    return result.returncode,result.stdout.strip()

def main():
    queue=deque((s,d,l,1024,128) for s,d in ((0,8),(1,9)) for l in range(2**d))
    leaves=[]
    with ThreadPoolExecutor(max_workers=4) as pool,open("dense_left_cover.log","w",buffering=1) as log:
        active=set()
        while queue or active:
            while queue and len(active)<4:
                task=queue.popleft()
                f=pool.submit(verify,task);f.task=task;active.add(f)
            done,active=wait(active,return_when=FIRST_COMPLETED)
            for f in done:
                s,d,l,N,D=f.task
                rc,msg=f.result()
                print(*f.task,rc,msg,file=log)
                if rc==0:
                    leaves.append(f.task)
                elif N<2048:
                    queue.append((s,d,l,2048,192))
                elif d<14:
                    queue.append((s,d+1,2*l,N,D));queue.append((s,d+1,2*l+1,N,D))
                else:
                    raise RuntimeError((f.task,msg))
    for s in (0,1):
        intervals=sorted((l*2**(18-d),(l+1)*2**(18-d)) for sy,d,l,*_ in leaves if sy==s)
        assert intervals[0][0]==0 and intervals[-1][1]==2**18
        assert all(x[1]==y[0] for x,y in zip(intervals,intervals[1:]))
    print("Verified both complete boundary intervals",len(leaves))
if __name__=="__main__": main()
