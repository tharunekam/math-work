"""Refine prior certified rank caps with independent modular screens and Pocklington."""
from rank_inputs import *
from functools import lru_cache
from math import gcd
assert 1618034**2-1618034*1000000-1000000**2>0
assert 1618034**10000 < (1<<6943)*1000000**10000
old=R.copy();checks=0;hit_count=0;seen=set()
for line in open('screen_rank_4_5.txt'):
 mask,m,J,test,B,bit,cap,hits,*rest=map(int,line.split());U=frozenset(q for i,q in enumerate(V) if mask>>i&1);k=0 if m==1 else 1;D=prod(U);phi=prod(q-1 for q in U);h=2*m*D
 assert len(U) in (4,5) and m in (1,3) and J==2000000 and (U,m) not in seen;seen.add((U,m))
 assert len(rest)==hits and len(set(rest))==hits and all(p%h==1 and p%5 in (1,4) and h<p<=h*J+1 for p in rest)
 N=(6943*phi*(1 if m==1 else 2)+10000*2**len(U)*(1 if m==1 else 2))*16//10000
 bit=((h*(J+1)+1)**16).bit_length()-1; costs=sum((p**16).bit_length()-1 for p in rest);cap=hits+(N-costs)//bit
 assert costs<=N and all((p**16).bit_length()-1<=bit for p in rest)
 a=list(R[U]);a[k]=min(a[k],cap);R[U]=tuple(a);checks+=test;hit_count+=hits
assert len(seen)==252
print('screened',checks,'hits',hit_count,'rank entries improved',sum(a!=b for s in R for a,b in zip(R[s],old[s])),flush=True)
@lru_cache(None)
def luc(n):
 a,b,s=2,1,1
 for x in bin(n)[2:]:
  c,d,e=a*a-2*s,a*b-s,b*b+2*s
  if x=='0':a,b,s=c,d,1
  else:a,b,s=d,e,-1
 return a
def primitive(S,m):
 n=d=1
 for j in range(len(S)+1):
  for T in combinations(S,j):
   if (len(S)-j)%2:d*=luc(m*prod(T))
   else:n*=luc(m*prod(T))
 q,r=divmod(n,d);assert not r;return q
J=json.load(open('complete_pair_certs.json'));certs={int(k):v for k,v in J['certs'].items()};done=set()
def check(p):
 if p in done:return
 rows=certs[p]
 if p==2: assert rows==[]
 else:
  assert p>2 and p%2 and len({q for q,e,a in rows})==len(rows)
  F=1
  for q,e,a in rows:
   assert 1<q<p and e>=1;check(q);F*=q**e
   assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
  assert (p-1)%F==0 and F*F>p
 done.add(p)
for p in certs:check(p)
seen=set();improved=0
for row in J['rows']:
 S=tuple(row['S']);m=row['m'];h=2*m*prod(S);assert (S,m) not in seen;seen.add((S,m));k=m==3
 n=primitive(S,1)
 if m==3:n,rem=divmod(primitive(S,3),n);assert rem==0
 assert n==row['n']==prod(q**e for q,e,ok,b in row['chunks'])
 bounds=[]
 for q,e,ok,b in row['chunks']:
  assert q in done and e>=1 and ok;bound=int(q%h==1 and q%5 in (1,4));assert b==bound;bounds.append(bound)
 oldcap=R[frozenset(S)][k];assert oldcap==row['old'];cap=min(oldcap,sum(bounds));assert cap==row['cap'];a=list(R[frozenset(S)]);a[k]=cap;R[frozenset(S)]=tuple(a);improved+=cap<oldcap
assert len(seen)==9 and improved==9
print('Pocklington nodes',len(done),'complete factor rows',len(seen),'pair caps improved',improved,flush=True)
