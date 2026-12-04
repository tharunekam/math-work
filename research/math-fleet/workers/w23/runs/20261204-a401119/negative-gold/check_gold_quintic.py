from pathlib import Path
from math import prod
import json
P=Path(__file__).parent
def mul(x,y,n,red):
 a=0
 while y:
  if y&1:a^=x
  x<<=1
  if x>>n:x^=(1<<n)|red
  y>>=1
 return a
def power(x,e,n,red):
 a=1
 while e:
  if e&1:a=mul(a,x,n,red)
  x=mul(x,x,n,red);e//=2
 return a
def primes(x):
 out=[];d=2
 while d*d<=x:
  if x%d==0:
   out.append(d)
   while x%d==0:x//=d
  d+=1
 if x>1:out.append(x)
 return out
result=[]
for line in (P/'gold_quintic_count.out').read_text().splitlines():
 n,red,d,delta,b,*xs=map(int,line.split());M=2**n-1
 assert power(2,M,n,red)==1 and all(power(2,M//p,n,red)!=1 for p in primes(M))
 assert len(set(xs+[x^1 for x in xs]))==delta and all(x%2==0 for x in xs)
 assert all((power(x,d,n,red)^power(x^1,d,n,red))==b for x in xs)
 for x in xs:
  if x in (0,1):continue
  t=mul(x,x^1,n,red);u=power(t,M-1,n,red)
  assert power(u,5,n,red)^power(u,4,n,red)^power(u,3,n,red)==b
 result.append(dict(n=n,modulus=(1<<n)|red,exponent=d,b=b,pair_representatives=xs,certified_lower_bound=delta))
def triples(x):return x*(x-1)*(x-2)
genera=[]
for k in range(2,10):
 D=2**k+1;h=(D+1)//2;w=(D-1)//4;C=triples(D);F=triples(D-h);T=triples(D-2)
 assert C%D==0 and (C-F)%h==0 and (C-T)%2==0
 g2=2-2*C+C-C//D+C-F-(C-F)//h+w*(C-T)
 B=C//D+F+(C-F)//h+w*(T+(C-T)//2)
 assert g2%2==0 and 0<g2//2<=D**3 and B<=D**4
 genera.append(dict(k=k,degree=D,triple_genus=g2//2,bad_points=B))
assert genera[0]==dict(k=2,degree=5,triple_genus=12,bad_points=65)
print(json.dumps(dict(finite_witness_replay=result,triple_cover_arithmetic=genera),indent=2))
