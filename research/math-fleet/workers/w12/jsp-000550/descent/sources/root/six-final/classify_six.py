"""All odd positive six-term product centers below a certified cap."""
from math import isqrt,gcd
import json
def root6floor(n):
 x=1<<((n.bit_length()+5)//6)
 while True:
  y=(5*x+n//x**5)//6
  if y>=x:break
  x=y
 assert x**6<=n<(x+1)**6
 return x
def G(c):return (c*c-1)*(c*c-9)*(c*c-25)
def classify(v,u,cap):
 assert gcd(u,v)==1 and 1<=v<u<=10*v
 S=1<<(2*cap.bit_length()+24);L=root6floor(u*S**6//v)
 assert v*L**6<u*S**6<v*(L+1)**6
 scales=[d for d in range(1,isqrt(225*(u-v))+1,2) if 225*(u-v)%(d*d)==0]
 ans=set();tested=steps=0;k=1
 while k<=cap:
  assert k*k<S
  D=S*k*k;lo=L*k*k-111*S;hi=L*k*k+111*S;capq=min(2*k-1,cap)
  stack=[(1,1,2,1)]
  while stack:
   a,b,c,d=stack.pop();p,q=a+c,b+d
   if q>capq:continue
   steps+=1
   if p*D>lo*q:stack.append((a,b,p,q))
   if p*D<hi*q:stack.append((p,q,c,d))
   if not(k<=q and lo*q<p*D<hi*q) or p%2==0 or q%2==0:continue
   tested+=1
   for g in scales:
    x,y=g*q,g*p
    if 7<=x<=cap and v*G(y)==u*G(x):ans.add((x,y))
  k*=2
 return dict(ratio=[u,v],x_upper=cap,primitive_odd_directions_tested=tested,mediants_visited=steps,
  possible_odd_scales=scales,doubled_centers=sorted(ans),binomial_indices_earlier_later=[[(x+5)//2,(y+5)//2] for x,y in sorted(ans)],disjoint=[p for p in sorted(ans) if p[1]-p[0]>=12])
if __name__=='__main__':
 z=[classify(v,u,10**37) for v,u in [(1,2),(1,5),(1,10),(2,5)]]
 assert all(not x['disjoint'] for x in z)
 print(json.dumps(z,indent=2))
