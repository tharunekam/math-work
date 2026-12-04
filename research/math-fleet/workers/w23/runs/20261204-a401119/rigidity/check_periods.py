from pathlib import Path
from math import gcd
import json,sys
sys.path.insert(0,str(Path(__file__).parent))
from quad_span import field
out=[]
for n in range(2,9):
 q=1<<n;M=q-1;lg,E=field(n);checks=0
 def pw(x,d):return E[lg[x]*d%M] if x else 0
 for d in range(1,q):
  bits=[i for i in range(n) if (d>>i)&1];D=[pw(x,d)^pw(x^1,d) for x in range(q)]
  for h in range(q):
   if len(bits)==1:p=True
   elif len(bits)==2:p=pw(h,2**gcd(n,bits[1]-bits[0]))==h
   else:p=h<2
   actual=all(v==D[x^h] for x,v in enumerate(D))
   assert p==actual,(n,d,h);checks+=1
 out.append(dict(n=n,primitive_basis_mask=E[1],exponents=q-1,period_tests=checks))
print(json.dumps(out,indent=2))
