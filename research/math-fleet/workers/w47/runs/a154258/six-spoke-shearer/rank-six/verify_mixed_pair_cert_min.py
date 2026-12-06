"""Verify mixed certificates without SymPy, primality or factorization oracles."""
import json
from math import gcd,lcm,isqrt,prod
from itertools import combinations
from fractions import Fraction
from pathlib import Path
J=json.load(open('mixed_pair_cert_min.json'));C={int(k):v for k,v in J['certs'].items()};done=set()
def fib(n):
 if n==0:return 0,1
 a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
def quotient(S,m):
 a=1;b=1
 for k in range(len(S)+1):
  for T in combinations(S,k):
   f,g=fib(m*prod(T));L=2*g-f
   if (len(S)-k)%2:b*=L
   else:a*=L
 z,r=divmod(a,b);assert r==0;return z
def U(k,P,Q,n):
 # X^2=P*X-Q. The coefficient of X in X^k is U_k.
 def mul(x,y):
  a,b=x;c,d=y
  return ((a*c-Q*b*d)%n,(a*d+b*c+P*b*d)%n)
 a=(1,0)
 for bit in bin(k)[2:]:
  a=mul(a,a)
  if bit=='1':a=mul(a,(0,1))
 return a[1]
def check(n):
 if n in done:return
 z=C[n]
 if n==2:assert z=={}
 else:
  assert n>2 and n%2==1
  fm=fp=1
  assert len({q for q,e,a in z['minus']})==len(z['minus'])
  assert len({q for q,e in z['plus']})==len(z['plus'])
  for q,e,a in z['minus']:
   assert 2<=q<n and e>=1;check(q);fm*=q**e
   assert (n-1)%q==0 and pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
  assert (n-1)%fm==0
  if z['plus']:
   P,Q=z['P'],z['Q'];assert gcd(Q*(P*P-4*Q),n)==1 and U(n+1,P,Q,n)==0
   for q,e in z['plus']:
    assert 2<=q<n and e>=1;check(q);fp*=q**e
    assert (n+1)%q==0 and gcd(U((n+1)//q,P,Q,n),n)==1
  assert (n+1)%fp==0
  d=gcd(fm,fp);h=lcm(fm,fp)
  assert h+1>isqrt(n)
  if 2%d==0:
   # CRT by Bezout; modulo fp/d=1 also valid.
   t=(-2//d)*pow(fm//d,-1,fp//d)%(fp//d)
   r=(1+fm*t)%h
   assert r%fm==1%fm and r%fp==(-1)%fp
   assert (r if r>=2 else r+h)>isqrt(n)
 done.add(n)
for n in C:check(n)
old={(tuple(r['S']),r['m']):r['new'] for r in json.load(open('pair20_caps.json'))}
for r in J['rows']:
 S=tuple(r['S']);m=r['m'];n=quotient(S,m)
 if m==3:n,rem=divmod(n,quotient(S,1));assert rem==0
 assert len({p for p,e in r['chunks']})==len(r['chunks'])
 assert all(p in done and e>=1 for p,e in r['chunks']) and prod(p**e for p,e in r['chunks'])==n
 h=2*m*prod(S);assert r['new']==sum(p%h==1 and p%5 in (1,4) for p,e in r['chunks'])<r['old']==old[S,m]
 print(S,m,'exact quotient factorization and cap',r['old'],'->',r['new'])
print('verified certificate nodes',len(done),'new pair bounds',len(J['rows']))
