"""Independent one-pass prefix-denominator solver; every update uses only
a linear diagonal, with no internal polynomial quotient/long division."""
from rank_circle_family import R,m,n,z,rank,degree
from math import prod
from functools import lru_cache
@lru_cache(None)
def stream_actual():
 old={0:R.one};D=R.one
 for i in range(1,rank+1):
  new={};h=n-rank+i
  for j in range(i+1):
   if j==i:
    diag=h;v=z*new[j-1]+h*old[j-1]
   else:
    diag=(m-j)*h-(i-j)*z;v=h*old[j]
    if j:v+=(m-j)*((i-j+1)*z*new[j-1]+h*old[j-1])
   if j:del old[j-1]
   for prev in (old,new):
    for ix in prev:prev[ix]=prev[ix]*diag
   D*=diag
   new[j]=v
  old=new
 H=prod((n-rank+i for i in range(1,rank+1)),start=R.one)
 orig=prod(((m-a)*(n-b)-(rank-a-b)*z for a in range(rank) for b in range(rank-a)),start=R.one)
 assert D==H*orig
 out=old[rank].exquo(H)
 assert out.evaluate(z,0)==orig.evaluate(z,0)
 assert all(0<=i+k-rank<=degree and 0<=j+k-rank<=degree and 0<=k<=degree for i,j,k in out)
 return out
def run():
 import sys,time
 start=time.monotonic();v=stream_actual();print(rank,len(v),'stream seconds',time.monotonic()-start,flush=True)
 if '--compare' in sys.argv:
  from rank_circle_family import actual
  assert actual()==v;print('exactly equal to independent original prefix quotients',flush=True)
if __name__=='__main__':run()
