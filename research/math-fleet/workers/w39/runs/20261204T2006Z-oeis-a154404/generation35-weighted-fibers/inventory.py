from collections import Counter
from math import gcd,prod
from sympy import factorint
import json,sys,time
proved={2}
def certify(p):
    if p in proved:return
    fac={int(q):int(e) for q,e in factorint(p-1).items()}
    assert all(1<q<p and e>0 for q,e in fac.items()) and prod(q**e for q,e in fac.items())==p-1
    for q in fac:certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac):break
    else:raise AssertionError(p)
    proved.add(p)
f=[0,1]
for _ in range(2000):f.append(f[-1]+f[-2])
periods=[192,216,240,288,360,270,200,320,432,252,210,198,336,720,264,480,300,234,324,504,540,576]
# New periods are supplied by a separate file; all exclusions must be certified.
try: periods+=json.load(open('extra-periods.json'))
except FileNotFoundError:pass
F={};excluded=set();faclog={}
for P in list(range(1,181))+periods:
 g=gcd(f[P],f[P+1]-1);fac={int(p):int(e) for p,e in factorint(g).items()};assert prod(p**e for p,e in fac.items())==g
 faclog[str(P)]={str(p):e for p,e in fac.items()}
 for p in fac:
  certify(p)
  if p==2 or p in F:continue
  a,b=0,1;vals=[]
  for _ in range(P):
   vals.append(a);a,b=b,(a+b)%p
   if (a,b)==(0,1):break
  else:raise AssertionError(p)
  assert P%len(vals)==0 and len(vals)%2==0
  F[p]=vals
 if P>180:excluded.update(d for d in range(182,P+1,2) if P%d==0)
json.dump(faclog,open('factors.json','w'),sort_keys=True,indent=2)
