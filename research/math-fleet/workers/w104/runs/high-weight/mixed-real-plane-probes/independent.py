from pathlib import Path
from math import gcd
from collections import Counter
import sys, hashlib

def rem(a,b):
 while a and a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
 return a

def pgcd(a,b):
 while b: a,b=b,rem(a,b)
 return a

def mul(a,b,p):
 c=0
 while b:
  if b&1:c^=a
  b>>=1;a<<=1
 return rem(c,p)

def pw(a,e,p):
 r=1
 while e:
  if e&1:r=mul(r,a,p)
  a=mul(a,a,p);e>>=1
 return r

def canon(d,n):
 M=(1<<n)-1
 return min((d<<k)%M for k in range(n))

models={};seen=set();counts=Counter();evaluations=0
for line in Path(sys.argv[1]).read_text().splitlines():
 mode,*vals=line.split();n,p,d,b,x,y,z,*extra=map(int,vals);Q=1<<n;M=Q-1;q=1<<(n//2)
 assert n%2==0 and p.bit_length()==n+1 and gcd(d,M)==1 and d==canon(d,n)
 assert (n,d) not in seen;seen.add((n,d));counts[(n,mode)]+=1
 if p not in models:
  a=2
  for k in range(1,n+1):
   a=mul(a,a,p)
   if k<=n//2:assert pgcd(a^2,p)==1
  assert a==2;models[p]=n
 D=lambda a:pw(a,d,p)^pw(a^1,d,p)
 trace=lambda a:pw(a,q,p)^a
 assert pw(b,q,p)!=b and len({x,x^1,y,y^1,z,z^1})==6
 for a in [x,x^1,y,y^1,z,z^1]:assert D(a)==b;evaluations+=1
 def plane(a,c,r):
  assert {trace(a),trace(c)}=={0,1} and D(a)==D(c) and r in (a^c,a^c^1) and trace(r)==1
  assert r!=0
  r_inv=pw(r,M-1,p)
  assert mul(r,r_inv,p)==1
  xs={mul(t,r_inv,p)&~1 for t in (a,a^1,c,c^1)}
  assert len(xs)==2 and all(D(v)==b for v in xs)
  return xs
 A=plane(*extra[:3]);assert A=={x,y}
 if mode=='W':
  assert len(extra)==6 and z in plane(*extra[3:]);assert len(A|plane(*extra[3:]))>=3
 else:
  assert mode=='P' and len(extra)==4 and 1<=extra[3]<=16*q
  # Independently check deterministic distinct-pair probe provenance.
  mask=Q//2-1;u64=(1<<64)-1
  h=((d*0x9e3779b97f4a7c15)^(n*0xbf58476d1ce4e5b9))&u64;h^=h>>30;h=h*0xbf58476d1ce4e5b9&u64;h^=h>>27
  assert z==2*((h&mask)+(extra[3]-1)*(((h>>32)&mask)|1)&mask)
print('models',len(models),'certificates',len(seen),'derivative_evaluations',evaluations,'counts',sorted(counts.items()))
assert len(seen)==sum(counts.values())
assert {d for n,d in seen if n==26} and sum(v for (n,_),v in counts.items() if n==26)==354
