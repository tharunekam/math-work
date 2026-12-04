from math import gcd
from itertools import product
from sympy import integer_nthroot
from collections import Counter
from time import monotonic
def primitive(n):
 return [(i,j) for j in range(1,n+1) for i in range(-n,n+1) if gcd(i,j)==1]
def run(h):
 count=Counter()
 t0=monotonic()
 for l,m in primitive(h):
  if not l or abs(l)==m:continue
  k,n=l**3,m**3
  q=n*n-k*k
  c=q*m
  for y,x in primitive(h):
   a,b,d=x*x,x*y,3*y*y
   f1=c*((n-2*k)*a+(n+2*k)*d)
   f2=q*l*((2*n-k)*a-(2*n+k)*d)
   f3=c*((n+k)*a+6*k*b+(n-k)*d)
   f4=q*l*(-(n+k)*a-6*n*b+(n-k)*d)
   f5=c*((n+k)*a-6*k*b+(n-k)*d)
   f6=q*l*(-(n+k)*a+6*n*b+(n-k)*d)
   f7=-m*(2*(2*k*n*n+k**3)*(a-d)+(n**3+5*k*k*n)*(a+d))
   f8=l*(2*(n**3+2*k*k*n)*(a-d)+(5*k*n*n+k**3)*(a+d))
   ss=f3>0
   if min(f3,f6,-f4,-f5) <=0 <=max(f3,f6,-f4,-f5):continue
   count['core']+=1
   for a1,a2 in [(f1,f2),(f2,f1)]:
    for z1,z2 in [(f7,f8),(f8,f7)]:
     ar=[-f4,-f5,-a1,f3,f6,a2,-z1,z2]
     if any((v>0)!=ss or not v for v in ar) or len(set(ar))!=8:continue
     count['eight']+=1
     R=f4**3-a1**3-z1**3
     if (R>0)!=ss or not R:continue
     count['nine-positive']+=1
     if 'example' not in count:
      print('near',l,m,y,x,ar,R,flush=True); count['example']=1
     rt,ok=integer_nthroot(abs(R),3)
     if ok:print('HIT',ar,rt,flush=True)
 print(h,dict(count),monotonic()-t0,flush=True)
if __name__=='__main__':
 import sys
 run(int(sys.argv[1]))
