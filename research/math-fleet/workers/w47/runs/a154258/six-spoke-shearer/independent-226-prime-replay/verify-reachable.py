"""Independent exact certificate replay, no Sympy, mpmath, CM, or probable-prime tests.
Affine point operations check every denominator is a unit. Thus reductions to
all prime divisors preserve the operations, including the point at infinity.
The Hasse bound and recursively proven q force N prime.
"""
import json, gzip
from math import gcd,isqrt
from pathlib import Path
from collections import Counter

def inv(a,n):
 r,s=n,a%n;u,v=0,1
 while s:
  q=r//s;r,s=s,r-q*s;u,v=v,u-q*v
 assert r==1 and (a*u)%n==1
 return u%n

def step(P,Q,A,B,n):
 if P is None:return Q
 if Q is None:return P
 x,y=P;X,Y=Q
 if x==X and (y+Y)%n==0:return None
 if x==X:
  assert y==Y
  numerator=3*x*x+A;denominator=2*y
 else:numerator=Y-y;denominator=X-x
 lam=numerator*inv(denominator,n)%n
 X3=(lam*lam-x-X)%n;Y3=(lam*(x-X3)-y)%n
 assert (Y3*Y3-X3**3-A*X3-B)%n==0
 return X3,Y3

def times(P,k,A,B,n):
 # Left-to-right ladder, unlike the discovery's right-to-left multiplication.
 R=None
 for b in bin(k)[2:]:
  R=step(R,R,A,B,n)
  if b=='1':R=step(R,P,A,B,n)
 return R

def lucas(i):
 x,y=2,1
 for _ in range(i):x,y=y,x+y
 return x

def verify():
 x=json.load(gzip.open('certificate-reachable.json.gz','rt'));assert x['complete'];N=x['N'];cert={int(k):v for k,v in x['cert'].items()};seen=set();kinds=Counter()
 def check(n):
  if n in seen:return
  assert n>=2;c=cert[n];kind=c['kind']
  if kind=='trial':assert all(n%d for d in range(2,isqrt(n)+1))
  elif kind=='pocklington':
   F=1;used=set()
   for q,e,a in c['factors']:
    assert q<n and q not in used and e>=1;used.add(q);check(q);F*=q**e;assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1
   assert (n-1)%F==0 and F*F>n
  elif kind=='elliptic':
   A,B,m,q=(c[k] for k in ('A','B','m','q'));P=tuple(c['P']);Q=tuple(c['Q']);assert 1<q<n and m%q==0;check(q)
   assert q>(isqrt(isqrt(n))+2)**2 and gcd(6,n)==1 and gcd(4*A**3+27*B**2,n)==1
   for u,v in (P,Q):assert 0<=u<n and 0<=v<n and (v*v-u**3-A*u-B)%n==0
   assert times(P,m//q,A,B,n)==Q and times(Q,q,A,B,n) is None
  else:raise AssertionError(kind)
  seen.add(n);kinds[kind]+=1
 check(N);reachable=len(seen)
 for n in cert:check(n)
 def primitive(m):
  a,b=19,31;num=lucas(m*a*b)*lucas(m);den=lucas(m*a)*lucas(m*b);q,r=divmod(num,den);assert r==0;return q
 Q,r=divmod(primitive(3),primitive(1));assert r==0 and Q==N
 period=6*19*31;f=[0,1]
 for _ in range(period):f.append((f[-1]+f[-2])%N)
 assert f[period:period+2]==[0,1];assert all(f[period//p:period//p+2]!=[0,1] for p in (2,3,19,31))
 # A matrix power check independent of ordinary Fibonacci recurrence.
 def matmul(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in (0,1))%N for i in (0,1) for j in (0,1))
 def mpow(k):
  a,b=(1,0,0,1),(1,1,1,0)
  while k:
   if k&1:a=matmul(a,b)
   b=matmul(b,b);k//=2
  return a
 assert mpow(period)==(1,0,0,1)
 assert all(mpow(period//p)!=(1,0,0,1) for p in (2,3,19,31))
 assert N%period==1 and N%5 in (1,4)
 out=dict(N=N,digits=len(str(N)),period=period,old_cap=6,new_cap=1,verified_nodes=len(seen),root_reachable=reachable,node_kinds=dict(kinds),status='EXACT_PRIME_PROVED')
 Path('prime-19-31-m3-verified.json').write_text(json.dumps(out,sort_keys=True)+'\n');print(json.dumps(out,sort_keys=True),flush=True)
if __name__=='__main__':verify()
