"""Half-degree complex polynomial sufficient criterion."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'search'))
from exact_coefficients import choose,chain_coefficient
from threshold import enum
from math import comb
def coefficient(n,m):
 r=n-1
 dp={0:1};mt=0
 for a in reversed(m[1:]):
  nd={}
  for u,v in dp.items():
   for c in range(r-u+1):
    f=choose(n*(u+c)-mt,a)
    if f:nd[u+c]=nd.get(u+c,0)+v*choose(r-u,c)*f
  mt+=a;dp=nd
 L=sum(dp.values())
 A=[0]*4
 for s in range(n+1):
  b=n-1-s
  if s==n:
   A[s%4]+=chain_coefficient([n-1]*n,m);continue
  dp={0:1};mt=0
  for h,a in enumerate(reversed(m[1:]),1):
   nd={}
   for u,v in dp.items():
    for c in (0,1):
     v2=u+c
     if v2>s or s-v2>n-h:continue
     f=choose(b*h+n*v2-mt,a)
     if f:nd[v2]=nd.get(v2,0)+v*f
   dp=nd;mt+=a
  A[s%4]+=sum(dp.values())
 re,im=A[0]-A[2],A[1]-A[3]
 return 2**n*L*L-n**(2*r)*(re*re+im*im),L,re,im
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  bad=0;worst=(0,None)
  for m in enum(n,n*(n-1)):
   val,*_=coefficient(n,m)
   if val<0:
    bad+=1;worst=min(worst,(val,m))
  print(n,bad,worst,flush=True)
