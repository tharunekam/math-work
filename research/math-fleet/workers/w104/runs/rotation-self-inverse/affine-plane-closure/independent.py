import json, math
from pathlib import Path
rows=json.loads(Path(__file__).with_name('plane_closure_results.json').read_text())
checked=0; provenance=0
for row in rows:
 n,p=row['n'],row['poly']; Q=1<<n; M=Q-1
 def mul(a,b):
  c=0
  while b:
   if b&1:c^=a
   b>>=1;a<<=1
   if a&Q:a^=p
  return c
 def powf(a,k):
  r=1
  while k:
   if k&1:r=mul(r,a)
   a=mul(a,a);k>>=1
  return r
 def div(a,b):
  assert b
  return mul(a,powf(b,M-1))
 v=1; seen=set()
 for i in range(M):
  assert v and v not in seen;seen.add(v);v=mul(v,2)
 assert v==1 and len(seen)==M
 for w in row['examples']:
  d,b,xs=w['d'],w['b'],w['xs'];assert math.gcd(d,M)==1 and len(set(xs))==3
  def D(x):return powf(x,d)^powf(x^1,d)
  def seed(x):
   if x==0:return True
   t=div(x,x^1);a=powf(t,d)
   return any(a==powf(t,1<<j) or mul(a,powf(t,1<<j))==1 for j in range(n))
  pairs={x for x in xs if seed(x)}
  for x,y in w['seed_planes']:
   assert x!=y and seed(x) and seed(y) and D(x)==D(y)
   for a in [x^y,x^y^1]:
    z=sorted({div(u,a)&~1 for u in [x,x^1,y,y^1]})
    assert len(z)==2 and D(z[0])==D(z[1])
    if D(z[0])==b:pairs.update(z)
  assert len({u for x in xs for u in [x,x^1]})==6
  assert all(D(u)==b for x in xs for u in [x,x^1]);checked+=1
  if set(xs)<=pairs:provenance+=1
print({'certificates':checked,'derivative_evaluations':6*checked,'seed_provenance':provenance})
assert checked==provenance==48
