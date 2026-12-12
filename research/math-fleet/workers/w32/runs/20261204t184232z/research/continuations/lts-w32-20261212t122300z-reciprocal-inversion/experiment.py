"""Research only: independent integer Cartesian replay; requires sympy."""
import json, math
from collections import Counter
from itertools import product
from sympy import factorint
SEEDS=[(2,1),(3,2),(4,1),(5,2),(6,1),(5,4),(7,2),(6,5)]
UNITS=((1,0),(-1,0),(0,1),(0,-1))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def norm(a): return a[0]**2+a[1]**2
def neg(a): return (-a[0],-a[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def valid(b):
 q=norm(b)
 return q>1 and q%2==1 and math.gcd(*b)==1 and all(p%4==1 and e==1 for p,e in factorint(q).items())
def orbit(b):
 return sorted({mul(x,u) for x in (b,conj(b)) for u in UNITS})
def build(k):
 fs=SEEDS[:k];a=(1,0)
 for f in fs:a=mul(a,f)
 P=norm(a);seen={a,neg(a)};bs=[]
 for bits in product((0,1),repeat=k):
  z=(1,1)
  for f,bit in zip(fs,bits):z=mul(z,conj(f) if bit else f)
  for u in UNITS:
   b=add(a,mul(z,u))
   assert norm(add(b,neg(a)))==2*P
   if b not in seen and valid(b):
    assert norm(add(a,b))==2*norm(b)
    bs.append(b);seen.update((b,neg(b)))
 return a,bs
def control(bs,s):
 used=set();out=[]
 for i,b in enumerate(bs):
  opts=[z for z in orbit(b) if z not in used and neg(z) not in used]
  z=opts[((i+1)*(i+s+3)*17+s*31)%len(opts)]
  out.append(z);used.update((z,neg(z)))
  assert norm(z)==norm(b)
 return out
def metrics(bs):
 ns=list(map(norm,bs));M=math.lcm(*ns)
 A=[(x*(M//q),-y*(M//q)) for (x,y),q in zip(bs,ns)]
 assert len(set(A))==len(A) and not(set(A)&{neg(z) for z in A})
 cnt=Counter((x+u)**2+(y+v)**2 for x,y in A for u,v in A)
 x,y=A[0];pin=Counter((x+u)**2+(y+v)**2 for u,v in A)
 assert max(map(norm,A))<M*M
 return dict(n=len(A),K=len(cnt),edges=sum(cnt.values()),first_pin_K=len(pin),first_pin_max=max(pin.values()),max_mixed_multiplicity=max(cnt.values()),distinct_norms=len(set(ns)),M=str(M),max_raw_radius_sq=str(max(map(norm,A))),gcd=str(math.gcd(*cnt)))
if __name__=='__main__':
 rows=[]
 for k in range(2,9):
  a,bs=build(k)
  for cap in sorted({min(x,len(bs)) for x in (24,64,160)}):
   if cap<2:continue
   w=[a]+bs[:cap]
   rows.append(dict(k=k,denominators=w,result=metrics(w),controls=[metrics(control(w,s)) for s in range(3)]))
 print(json.dumps(rows,indent=2))
