"""Independent verifier: matrix Lucas recurrence, exact CRT via Bezout,
trial division, segmented sieve, ascending candidates. No probable-prime input.
"""
import json
from math import gcd,lcm,prod,isqrt
from heapq import heapify,heappop,heappush
from itertools import combinations
from pathlib import Path

def egcd(a,b):
 if b==0:return a,1,0
 g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y
def merge(c,d):
 a,m=c;b,n=d;g,x,y=egcd(m,n)
 if (b-a)%g:return None
 z=m//g*n;r=(a+m*((b-a)//g*x%(n//g)))%z
 assert r%m==a%m and r%n==b%n
 return r,z
def luc(k,P,Q,N):
 # U_k is lower left coefficient of [[P,-Q],[1,0]]^k.
 def mm(a,b):return tuple(sum(a[i*2+h]*b[h*2+j] for h in range(2))%N for i in range(2) for j in range(2))
 a=(1,0,0,1);b=(P,-Q,1,0)
 while k:
  if k&1:a=mm(a,b)
  b=mm(b,b);k//=2
 return a[2]
def isprime_trial(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def quotient(S,m):
 def L(k):
  a,b=2,1
  for _ in range(k):a,b=b,a+b
  return a
 a,b=S
 r=L(m*a*b)*L(m);d=L(m*a)*L(m*b)
 assert r%d==0;r//=d
 if m==3:
  d=quotient(S,1);assert r%d==0;r//=d
 return r

def candidates(N,classes,L):
 heap=[(r+max(0,(L-r+d-1)//d)*d,d) for r,d in classes];heapify(heap);z=1;seen=set();small=[]
 while True:
  x,d=heappop(heap);heappush(heap,(x+d,d))
  if x in seen:continue
  if z*x>N:return small,x
  seen.add(x);small.append(x);z*=x

def verify(r):
 S=r['S'];m=r['m'];N=r['N'];h=2*m*prod(S);known=r['known'];assert all(isprime_trial(p) and e>0 for p,e in known)
 assert prod(p**e for p,e in known)*N==quotient(S,m)
 F=G=1;P=r['P'];Q=r['Q']
 for p,e,a in r['minus']:
  assert isprime_trial(p) and e>0 and pow(a,N-1,N)==1 and gcd(pow(a,(N-1)//p,N)-1,N)==1
  F*=p**e
 assert (N-1)%F==0 and F==r['F']
 assert gcd(Q*(P*P-4*Q),N)==1 and luc(N+1,P,Q,N)==0
 for p,e in r['plus']:
  assert isprime_trial(p) and e>0 and gcd(luc((N+1)//p,P,Q,N),N)==1
  G*=p**e
 assert (N+1)%G==0 and G==r['G']
 classes=set()
 for v in (1,-1):
  for a in (1,4):
   z=merge((1,h),(a,5));z=merge(z,(1,F)) if z else None;z=merge(z,(v,G)) if z else None
   if z:classes.add(z)
 assert classes=={tuple(x) for x in r['classes']}
 small,nxt=candidates(N,classes,2)
 assert small==r['small'] and nxt==r['next'] and len(small)==r['residual_cap']
 assert r['cap']==len(small)+sum(p%h==1 and p%5 in (1,4) for p,e in known)
 print('partial order verified',S,m,r['cap'],flush=True)
 return classes

def segmented(B):
 small=[p for p in range(2,isqrt(B)+1) if isprime_trial(p)]
 for lo in range(2,B+1,1<<18):
  hi=min(B+1,lo+(1<<18));a=bytearray(b'\1')*(hi-lo)
  for p in small:
   start=max(p*p,((lo+p-1)//p)*p)
   if start<hi:a[start-lo:hi-lo:p]=b'\0'*((hi-1-start)//p+1)
  yield from (lo+i for i,v in enumerate(a) if v)

rows=json.load(open('partial-order-caps.json'));D={(tuple(r['S']),r['m']):r for r in rows}
for r in rows:verify(r)
for r in json.load(open('rough-order-caps.json')):
 k=tuple(r['S']),r['m'];prior=D[k];N,F,U,B,a,L=(r[x] for x in ('N','F','U','B','a','L'))
 assert N==prior['N'] and F==prior['F'] and N-1==F*U and gcd(F,U)==1 and U>1
 assert pow(a,N-1,N)==1 and gcd(pow(a,F,N)-1,N)==1
 assert L==F*(B+1)+1
 n=0;batch=1
 for p in segmented(B):
  batch=batch*p%U;n+=1
 assert gcd(batch,U)==1 and n==r['primes_checked']
 classes={tuple(x) for x in prior['classes']};assert classes=={tuple(x) for x in r['classes']}
 small,nxt=candidates(N,classes,L);assert small==r['small'] and nxt==r['next']
 assert r['cap']==min(prior['cap'],len(small)+len(prior['known']))
 print('rough order verified',r['S'],r['m'],r['cap'],n,flush=True)
