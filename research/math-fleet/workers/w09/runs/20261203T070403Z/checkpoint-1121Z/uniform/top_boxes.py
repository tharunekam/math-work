"""Exact upper-set comparison on a continuum of large-dimension parameter values."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from itertools import accumulate
from top_transport import C
from functools import reduce
from pathlib import Path
import argparse,json,time

@lru_cache(None)
def densities(g):
 out=[]
 for d in range(2,3*g+1):
  a=(g-1)**d*g*g
  z=g**d
  rows=[]
  for u in range(g+1):
   row=[]
   for v in range(g+1):
    L=2*u+v
    val=a*C(L,d)-z*((g-u)*(g-v)*C(L,d)+u*(g-v)*C(L-2,d)+(g-u)*v*C(L-1,d)+u*v*C(L-3,d))
    row.append(val)
   rows.append(row)
  if any(y<0 for row in rows for y in row):out.append((d,rows))
 return tuple(out)

def ref(g,a,N):
 nums=[];dens=[]
 for k in range(g):
  # ratio for the hypergeometric pmf (k+1)/(k), omitting the combinatorial constant
  rr=a/(1-a)
  den=1-a-F(g-k-1,N)
  if den>0:
   rr=min(rr,(a-F(k,N))/den)
  if rr<=0:
   raise ValueError(('reference support truncated',g,str(a),N,k))
  r=F(g-k,k+1)*rr
  nums.append(r.numerator);dens.append(r.denominator)
 denprod=1
 for q in dens:denprod*=q
 w=[denprod]
 for a,b in zip(nums,dens):w.append(w[-1]*a//b)
 common=reduce(gcd,w)
 return [x//common for x in w]

def failure(g,ta,tb,N):
 ua=ref(g,ta,N);va=ref(g,2-2*tb-F(2,N),N)
 for d,ds in densities(g):
  prev=[0]*(g+2)
  for i,row in enumerate(ds):
   best=prev[-1]; cur=[best]; ss=0
   for j in range(g,-1,-1):
    ss+=row[j]*va[j]
    best=min(best,prev[j])
    cur.append(best+ss*ua[i])
   prev=cur[::-1]
  if min(prev)<0:return d
 return None

def cover(g,lo,hi,N,depth,out):
 d=failure(g,lo,hi,N)
 if d is None:
  out.append([str(lo),str(hi)])
  return
 if depth>=16:raise ValueError((g,str(lo),str(hi),N,d))
 mid=(lo+hi)/2
 cover(g,lo,mid,N,depth+1,out);cover(g,mid,hi,N,depth+1,out)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('N',type=int);ap.add_argument('g0',type=int);ap.add_argument('g1',type=int);args=ap.parse_args();N=args.N
 for g in range(args.g0,args.g1+1):
  start=time.monotonic();out=[]
  lo=F(1,2)-F(1,2*N);hi=F(31,34)+F(3,34*N)
  try:cover(g,lo,hi,N,0,out)
  except ValueError as e:
   print(json.dumps(dict(g=g,N=N,status='failed',reason=str(e),accepted=len(out))),flush=True)
  else:
   print(json.dumps(dict(g=g,N=N,status='proved',intervals=out,seconds=round(time.monotonic()-start,3))),flush=True)
  densities.cache_clear()
if __name__=='__main__':main()
