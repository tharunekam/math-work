"""Verify all twelve exact primitive Lucas pair quotient factorizations.
No probable-prime predicates; only integer arithmetic.
"""
from math import gcd,isqrt,prod
from pathlib import Path
import json
J=json.loads(Path(__file__).with_name('compact.json').read_text())
C={int(p):v for p,v in J['certs'].items()};done=set();R={}
def U(k,P,Q,n):
 # Compute U_k by repeated squaring in Z/nZ[X]/(X^2-PX+Q).
 # coefficient of X in X^k is U_k.
 a,b=1,0;x,y=0,1
 def mul(a,b,c,d):return (a*c-Q*b*d)%n,(a*d+b*c+P*b*d)%n
 while k:
  if k&1:a,b=mul(a,b,x,y)
  x,y=mul(x,y,x,y);k//=2
 return b
def prime(n):
 if n in done:return
 assert n>=2
 if n<=10**10:
  assert all(n%d for d in range(2,isqrt(n)+1));done.add(n);return
 c=C[n];kind=c['kind'];F=G=1
 if kind in ('minus','both'):
  rows=c['rows'] if kind=='minus' else c['minus'];assert len({q for q,e,a in rows})==len(rows)
  for q,e,a in rows:
   q=int(q);assert 1<q<n and e>=1;prime(q);F*=q**e
   assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
  assert (n-1)%F==0
 if kind in ('plus','both'):
  P,Q=c['P'],c['Q'];assert gcd(2*Q*(P*P-4*Q),n)==1 and U(n+1,P,Q,n)==0
  rows=c['rows'] if kind=='plus' else c['plus'];assert len({q for q,e in rows})==len(rows)
  for q,e in rows:
   q=int(q);assert 1<q<n and e>=1;prime(q);G*=q**e
   assert gcd(U((n+1)//q,P,Q,n),n)==1
  assert (n+1)%G==0
 if kind=='minus':assert F*F>n
 elif kind=='plus':assert (G-1)**2>n
 else:
  assert kind=='both';g=gcd(F,G);assert 2%g==0;mod=G//g;L=F*mod;k=(-2//g)*pow(F//g,-1,mod)%mod if mod>1 else 0;r=1+F*k
  if r==1:r+=L
  assert r%F==1%F and r%G==(-1)%G and (L+1)**2>n and r*r>n
 done.add(n)
def L(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a
def primitive(a,b,m):
 num=L(m*a*b)*L(m);den=L(m*a)*L(m*b);q,r=divmod(num,den);assert not r;return q
for (a,b),m,old,new,factors in J['rows']:
 N=primitive(a,b,m)
 if m==3:N,r=divmod(N,primitive(a,b,1));assert not r
 P=[(int(p),e) for p,e in factors];assert len({p for p,e in P})==len(P) and all(e>=1 for p,e in P)
 assert prod(p**e for p,e in P)==N
 for p,e in P:prime(p)
 h=2*m*a*b;cap=sum(p%h==1 and p%5 in (1,4) for p,e in P);assert cap==new<old
 R[(frozenset((a,b)),m)]=cap
assert len(R)==12
print('complete primitive quotients',len(R),'prime nodes',len(done),'large nodes',sum(p>10**10 for p in done),'old sum',sum(r[2] for r in J['rows']),'new sum',sum(r[3] for r in J['rows']))
