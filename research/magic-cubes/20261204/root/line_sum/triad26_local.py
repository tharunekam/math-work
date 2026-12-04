"""Produce and independently replay Q_p certificates on the prospective rank-26 row surface."""
import json
from pathlib import Path
from sympy import factorint,primerange,isprime
from functools import lru_cache
from math import gcd
D=(1144421889,349043376293530,137006962414679910)
here=Path(__file__).resolve().parent
def split(n,p):
 v=0
 while n%p==0:n//=p;v+=1
 return v,n
def iscube(s,d,p):
 if not s:return False
 v,u=split(s,p);w,t=split(d,p)
 if (v-w)%3:return False
 q=9 if p==3 else p;r=u*pow(t,-1,q)%q
 return r in (1,8) if p==3 else pow(r,(p-1)//gcd(3,p-1),p)==1
def build(p):
 # Every published tuple is verified directly, independently of the search bound.
 for n in [45,max(270,2*p+2),max(1100,3*p+3)]:
  xs=[a for a in range(2,n+1) if iscube(a**3+1,D[0],p)]
  ys=[c for c in range(2,n+1) if iscube(1+c**3,D[1],p)]
  for a in xs:
   for c in ys:
    if a!=c and iscube(c**3+a**3,D[2],p):
     return [a,1,c]
 return None
ps=sorted(set(map(int,primerange(2,501)))|{int(p) for d in D for p in factorint(d)})
out=[]
for p in ps:
 v=build(p)
 if v is None:print('unresolved',p);continue
 out.append([p,*v])
def independent(p,abc):
 # Existence of a nonzero local cube, by finite unit enumeration; no exponent criterion reused.
 assert isprime(p) and len(set(abc))==3 and min(abc)>0
 modulus=9 if p==3 else p
 cubes={u**3%modulus for u in range(1,modulus) if u%p}
 for i,d in enumerate(D):
  n=abc[i]**3+abc[(i+1)%3]**3
  h=0
  while n%p==0:n//=p;h+=1
  while d%p==0:d//=p;h-=1
  assert h%3==0 and n*pow(d,-1,modulus)%modulus in cubes
for p,*abc in out:independent(p,abc)
j=dict(classes=D,scope='Local points on original-row pair-sum surface only; a rational row or cube square does not follow.',finite_primes=ps,certificates=out,missing=sorted(set(ps)-{r[0] for r in out}),all_verified=len(out)==len(ps))
(here/'triad26_local.json').write_text(json.dumps(j,indent=2)+'\n')
print('points',len(out),'primes',len(ps),'missing',j['missing'])
