from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess,os
edges=[Fraction(1,16),Fraction(1,2),Fraction(11,16),Fraction(13,16),Fraction(15,16),Fraction(17,16),Fraction(19,16),Fraction(21,16),Fraction(3,2),Fraction(7,4),Fraction(2),Fraction(5,2),Fraction(3),Fraction(4),Fraction(6),Fraction(8),Fraction(16)]
def run(arg):
 j,lo,hi=arg
 with open(f'dense_right_tricov_{j}.log','w',buffering=1) as f:
  for res in (128,256,512):
   r=subprocess.run(['./dense_right_threeblock','8192','1.9714774672','.3365658871','.0000019',str(res),'1'],env=dict(os.environ,SCALAR_LO=str(float(lo)),SCALAR_HI=str(float(hi)),CENTRAL_RADIUS='.1875'),stdout=f)
   if r.returncode==0:return j,lo,hi,res,0
   if r.returncode!=2:return j,lo,hi,res,r.returncode
  return j,lo,hi,res,2
jobs=list(zip(range(len(edges)-1),edges,edges[1:]))
with ThreadPoolExecutor(5) as ex:
 result=[]
 for f in as_completed([ex.submit(run,j) for j in jobs]):
  r=f.result();print(*r,flush=True);result.append(r)
assert len(result)==len(jobs) and all(r[-1]==0 for r in result)
print('Exact closed scalar partition passed from 1/16 to 16.',flush=True)
