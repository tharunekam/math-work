"""Research only: exact active CRT normalization audit."""
import json, math
from sympy import factorint
from collections import defaultdict
from experiment import norm, control, build

def audit(bs):
 ns=list(map(norm,bs)); M=math.lcm(*ns); signs=defaultdict(set)
 for (x,y),q in zip(bs,ns):
  for p,e in factorint(q).items():
   assert e==1 and p%4==1 and y%p!=0
   signs[p].add(x*pow(y,-1,p)%p)
 assert all(len(v)<=2 for v in signs.values())
 inactive=math.prod(p for p,s in signs.items() if len(s)==1);active=M//inactive
 assert active==math.prod(p for p,s in signs.items() if len(s)==2)
 A=[(x*(M//q),-y*(M//q)) for (x,y),q in zip(bs,ns)]
 g=0
 for x,y in A:
  for u,v in A:g=math.gcd(g,(x+u)**2+(y+v)**2)
 expected=inactive*(4 if len({x%2 for x,y in A})==1 else 2)
 assert g==expected
 return dict(active_primes=sum(len(s)==2 for s in signs.values()),inactive_primes=sum(len(s)==1 for s in signs.values()),active_digits=len(str(active)),inactive_digits=len(str(inactive)),min_norm=min(ns),effective_subperiod=inactive<min(ns),gcd_matches=True)
if __name__=='__main__':
 rows=[]
 for k in range(2,9):
  a,bs=build(k)
  for cap in sorted({min(x,len(bs)) for x in (24,64,160)}):
   if cap<2:continue
   w=[a]+bs[:cap]
   rows.append(dict(k=k,n=len(w),construction=audit(w),controls=[audit(control(w,s)) for s in range(3)]))
 print(json.dumps(rows,indent=2))
