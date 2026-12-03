from fractions import Fraction as F
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'uniform'))
from top_boxes import ref

@cache
def put(g,j):
 M=3*g+2
 def cell(u,v):
  L=2*u+v
  a=(g-1)**L*g**(M-L)
  if j==1:return a-(g-u)*(g-v)*g**(3*g)
  return 2*a+L*(g-1)**max(0,L-1)*g**(M-L)-(g-u)*(2*g-v)*g**(3*g)
 return [[cell(i,v) for v in range(g+1)] for i in range(g+1)]
def test(g,lo,hi):
  u=ref(g,lo,229);v=ref(g,2-2*hi-F(2,229),229)
  for j in (1,2):
   old=[0]*(g+2)
   for k,row in enumerate(put(g,j)):
    cur=[0]*(g+2);best=old[-1];acc=0;cur[-1]=best
    for i in range(g,-1,-1):
     best=min(best,old[i]);acc+=u[k]*v[i]*row[i];cur[i]=best+acc
    old=cur
   if min(old)<0:return False
  return True
def cover(g,lo,hi,h):
 if test(g,lo,hi):return [(lo,hi)]
 if h==0:return None
 a=cover(g,lo,(lo+hi)/2,h-1)
 if a is None:return None
 b=cover(g,(lo+hi)/2,hi,h-1)
 return a+b if b is not None else None
if __name__=='__main__':
 for g in range(11,40):
  x=cover(g,F(114,229),F(3551,3893),9)
  print(g, len(x) if x is not None else None,flush=True)
