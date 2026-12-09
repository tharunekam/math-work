from fractions import Fraction as Q
from collections import defaultdict
from math import gcd
from sympy import integer_nthroot
from inventory import F,excluded,f,certify,proved
from sympy import factorint
import json
N=100000
phi=list(range(N+1))
for p in range(2,N+1):
 if phi[p]==p:
  for i in range(p,N+1,p):phi[i]-=phi[i]//p
P=[p for p in range(182,N+1,2) if p not in excluded]
def bound(p,ws):
 W=sum(w for m,w in ws);a=defaultdict(Q)
 for m,w in ws:
  g=gcd(p,m)
  if g==p or (p%4==0 and g==p//2):continue
  a[g]+=Q(w,W*phi[p//g])
 odd=max((min(2,phi[p//g])*v for g,v in a.items() if g%2),default=Q(0))
 even=Q(0)
 for g,v in a.items():
  if g%2:continue
  if p%4:cost=v
  else:
   h=gcd(p,p//2-g)
   cost=min(2,phi[p//g])*v if g==h else v+a.get(h,0)
  even=max(even,cost)
 return odd+even

def infinite(ws):
 W=sum(w for m,w in ws)
 return sum(Q(2*w,W*max(1,int(integer_nthroot(2*(N//m)**2//9,3)[0]))) for m,w in ws)
if __name__=='__main__':
 for ws in [[(3,1),(6,2),(12,1)],[(1,7),(2,11),(4,5)]]:
  print(ws, 'inf',infinite(ws),'top',sorted([(bound(p,ws),p) for p in P],reverse=True)[:30],flush=True)
