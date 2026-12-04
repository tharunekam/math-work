from weighted_local_rank import *
from math import prod

def seed_model():
 v,D,p0,K=seed_parameters([F(9),F(1),F(183,14)],[F(12),F(10),F(207,14)])
 p1=add(p0,K[0]);p2=add(p0,K[1])
 coordinate=lambda P:(P[1]+4*D)/(8*D)
 b1,b2=coordinate(p1),coordinate(p2)
 assert v==coordinate(p0) and 0<b1<b2<v<1
 assert root3((b1-v)/(b2-v))==F(4,3)
 roots=[q*r for f in (lambda b:F(1),lambda b:b/v,lambda b:(1-b)/(1-v)) for b,q in [(b1,F(1)),(b2,F(4,3))] for r in [root3(f(b))]]
 assert roots==[1,F(4,3),F(1,9),F(10,9),F(61,42),F(23,14)] and len(set(roots))==6 and min(roots)>0
 degenerate=[roots[i//3*2+(i%3)%2] for i in range(9)]
 assert len(set(degenerate))==6 and all(degenerate[3*i+j]**3+degenerate[0]**3==degenerate[3*i]**3+degenerate[j]**3 for i in range(3) for j in range(3))
 G4=(F(133817294987016101005867419785197860,74063303587102199822581412515786801),F(52059599097677103929484366223511324472553315190701608,20156012532566883646446760021631062526066791809988951))
 assert G4[1]**2==G4[0]**3+16*D**2
 for m in [1,3]:
  k4=small_mult(G4,m);b=coordinate(add(p0,k4))
  if root3(b/v)!=None and root3((1-b)/(1-v))!=None:break
 else:raise AssertionError
 K=K+[k4]
 pp,rows,r=proof(D,K);assert r==4
 return v,D,p0,p1,p2,K,m,pp,rows,roots
if __name__=='__main__':
 v,D,p0,p1,p2,K,m,pp,rows,roots=seed_model()
 print('v, D, b1, b2, q, reconstructed entries',v,D,(p1[1]+4*D)/(8*D),(p2[1]+4*D)/(8*D),F(4,3),roots)
 print('new generator kernel multiplier',m,'mod5 primes',pp,'rows',rows)
 print('E(F11) has order 12 since 11=2 mod 3 and prime is good.')
 with open('weighted_seed_model.txt','w') as w:
  print(D,file=w)
  for x,y in [p0,p1,p2]+K:print(x,y,file=w)
