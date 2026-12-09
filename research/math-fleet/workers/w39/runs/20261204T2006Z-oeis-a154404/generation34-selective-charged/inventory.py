from baseinventory import *
# Every prime of order P divides gcd(F_P,F_{P+1}-1).
periods=[192,216,240,288,360,270,200,320,432,252,210,198,336,720,264,480,300,234,324,504,540,576]
excluded=set();faclog={}
for P in periods:
 a,b=0,1
 for _ in range(P):a,b=b,a+b
 g=gcd(a,b-1);fac={int(p):int(e) for p,e in factorint(g).items()};assert prod(p**e for p,e in fac.items())==g
 faclog[str(P)]={str(p):e for p,e in fac.items()}
 for p in fac:
  certify(p)
  if p==2 or p in F:continue
  a,b=0,1;vals=[]
  for _ in range(P):
   vals.append(a);a,b=b,(a+b)%p
   if (a,b)==(0,1):break
  else:raise AssertionError(p)
  assert len(vals)>180 and P%len(vals)==0
  F[p]=vals
 excluded.update(d for d in range(182,P+1,2) if P%d==0)
json.dump(faclog,open('extended-factors.json','w'),sort_keys=True,indent=2)
