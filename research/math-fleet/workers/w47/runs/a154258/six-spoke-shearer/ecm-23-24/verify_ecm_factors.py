import json
from math import gcd,isqrt,prod
from itertools import combinations
from pathlib import Path
from collections import Counter
import numpy as np
C={int(k):v for k,v in json.load(open('new-prime-certs.json'))['certs'].items()};done=set()
def check(n):
 if n in done:return
 a=C[n]
 if n==2:assert a==[]
 else:
  assert n>2 and n%2==1 and len({q for q,e,b in a})==len(a)
  F=1
  for q,e,b in a:
   assert 2<=q<n and e>=1;check(q);F*=q**e
   assert pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
  assert (n-1)%F==0 and F*F>n
 done.add(n)
for n in C:check(n)
def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a
def primitive(S,m):
 a,b=S;n=luc(m*a*b)*luc(m);d=luc(m*a)*luc(m*b);q,r=divmod(n,d);assert r==0;return q
def quotient(S,m):
 x=primitive(S,1)
 if m==1:return x
 q,r=divmod(primitive(S,3),x);assert r==0;return q
P=[((7,13),1,[689667151970161]),((7,17),1,[239,10711,27932732439809]),((7,19),1,[10694421739,2152958650459]),((7,23),3,[9661,236235695207989,9952648158500556841649035737455844289]),((17,19),3,[2180251,7974165054439]),((13,31),3,[6117541,572318839,11617099579879]),((19,23),3,[23599,13791721,13538028586651])]
def iscert(p):
 if p in done:return True
 return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
out=[];caps=[];total=0
for S,m,PP in P:
 N=quotient(S,m);D=prod(S);assert len(set(PP))==len(PP) and all(iscert(p) for p in PP);Q=N
 for p in PP:
  assert Q%p==0 and p%(2*m*D)==1 and p%5 in (1,4)
  while Q%p==0:Q//=p
 if Q==1:caps.append(dict(S=S,m=m,N=N,primes=PP,cap=len(PP)))
 rows=[]
 for p in PP:
  F=[0,1]
  for _ in range(6*D):F.append((F[-2]+F[-1])%p)
  L=2*m*D;assert F[L:L+2]==[0,1] and all(F[L//q:L//q+2]!=[0,1] for q in (2,*S)+((3,) if m==3 else ()))
  def fib(n):
   if not n:return (0,1)
   a,b=fib(n//2);c=a*(2*b-a)%p;d=(a*a+b*b)%p
   return (d,(c+d)%p) if n%2 else (c,d)
  assert fib(L)==(0,1) and all(fib(L//q)!=(0,1) for q in (2,*S)+((3,) if m==3 else ()))
  A=F[2:6*D:6];B=F[4:6*D:6];whole=[];part={str(q):[] for q in S}
  def count(T):
   x=Counter((a+t)%p for a in A for t in T);y=Counter((b+t)%p for b in B for t in T)
   v=[max(x.values()),max(y.values()),max((x+y).values())]
   if p<2**61:
    t=np.asarray(T,dtype=np.int64);aa=((np.asarray(A,dtype=np.int64)[:,None]+t)%p).ravel();bb=((np.asarray(B,dtype=np.int64)[:,None]+t)%p).ravel();h=lambda a:int(np.unique(a,return_counts=True)[1].max());assert v==[h(aa),h(bb),h(np.concatenate([aa,bb]))]
   else:
    def hist(z):
     z=sorted(z);best=run=1
     for i in range(1,len(z)):
      run=run+1 if z[i]==z[i-1] else 1;best=max(best,run)
     return best
    aa=[(a+t)%p for t in T for a in A];bb=[(b+t)%p for t in T for b in B];assert v==[hist(aa),hist(bb),hist(aa+bb)]
   return v
  for b in range(6):
   T=[(t,F[t]**2%p) for t in range(b,6*D,6)];whole.append(count([x for _,x in T]));total+=2*D*D
   for q in S:
    G=[[] for _ in range(D//q)]
    for t,x in T:G[t%(D//q)].append(x)
    assert all(len(g)==q for g in G);part[str(q)].append(list(map(max,zip(*(count(g) for g in G)))));total+=2*D*D
  rows.append([p,m,whole,part])
 out.append(dict(S=S,rows=rows))
Path('ecm-explicit-incidence.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n');Path('ecm-exact-caps.json').write_text(json.dumps(caps,sort_keys=True,separators=(',',':'))+'\n')
assert len(done)==62 and total==51577092 and len(caps)==4
print('PASS',len(done),total,len(caps))
