from weighted_seed_control import *
import sys
v,D,p0,p1,p2,K,*_=seed_model();b1=(p1[1]+4*D)/(8*D)
if len(sys.argv)>2:
 K=[tuple(map(F,ln.split())) for ln in Path(sys.argv[2]).read_text().splitlines()[4:]]
 assert len(K)==4
for line in Path(sys.argv[1]).read_text().splitlines():
 c=list(map(int,line.split()));P=p0
 for k,n in zip(K,c):
  if n:P=add(P,small_mult(k if n>0 else neg(k),abs(n)))
 if P is None:
  print(c,'infinity');continue
 b=(P[1]+4*D)/(8*D)
 if b==v:
  print(c,'pivot');continue
 if P in (p1,p2):
  print(c,'known column');continue
 z=root3((b1-v)/(b-v))
 if z is None:continue
 s=root3(b/v);r=root3((1-b)/(1-v));assert s!=None and r!=None
 roots=[F(1),F(4,3),z,F(1,9),F(10,9),z*s,F(61,42),F(23,14),z*r]
 assert all(roots[3*i+j]**3+roots[0]**3==roots[3*i]**3+roots[j]**3 for i in range(3) for j in range(3))
 print(c,'EXACT',roots,'positive',min(roots)>0,'distinct',len(set(roots))==9,flush=True)
