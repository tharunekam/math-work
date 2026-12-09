"""Independent integer replay: fast doubling residue histograms, prime sieve, and separate capacity calculation."""
import json
from math import gcd,prod,isqrt
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
from functools import lru_cache
from sympy import factorint
HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'generation36-reflected-tail'
if not OLD.exists():OLD=HERE
N=100000;T=10**6
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
 if spf[p]==p:
  for j in range(p*p,N+1,p):
   if spf[j]==j:spf[j]=p
phi=[0,1]
for n in range(2,N+1):
 p=spf[n];t=n//p;phi.append(phi[t]*(p if t%p==0 else p-1))
sieve=bytearray(b'\1')*(T+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(T)+1):
 if sieve[p]:sieve[p*p::p]=b'\0'*((T-p*p)//p+1)
@lru_cache(None)
def fib(n,p=0):
 a,b=0,1
 for bit in bin(n)[2:]:
  c=a*(2*b-a);d=a*a+b*b
  a,b=(d,c+d) if bit=='1' else (c,d)
  if p:a%=p;b%=p
 return a,b
prime={2}
def prove(p):
 if p in prime:return
 if p<=T:assert sieve[p];prime.add(p);return
 fac=factorint(p-1);assert prod(int(q)**e for q,e in fac.items())==p-1
 for q in fac:assert 1<q<p;prove(int(q))
 for a in range(2,p):
  if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fac):break
 else:raise AssertionError(p)
 prime.add(p)
@lru_cache(None)
def G(n):
 a,b=fib(n);return gcd(a,b-1)
def order(p,n):
 assert fib(n,p)==(0,1)
 for q in factorint(n):
  while n%q==0 and fib(n//q,p)==(0,1):n//=int(q)
 return n
periods={};excluded=set()
for S,fac in json.load(open(OLD/'factors.json')).items():
 n=int(S);assert prod(int(q)**e for q,e in fac.items())==G(n)
 for q in fac:
  p=int(q);prove(p)
  if p!=2:periods[p]=order(p,n)
 excluded.update(d for d in range(182,n+1,2) if n%d==0)
assert len(periods)==256 and len(excluded)==72
@lru_cache(None)
def primitive(n):
 # One product of all maximal proper-divisor gcds, followed by saturation.
 d=prod(G(n//int(q)) for q in factorint(n));r=G(n)
 while gcd(d,r)!=1:r//=gcd(d,r)
 return r
extra={int(n):{int(q):e for q,e in a.items()} for n,a in json.load(open(HERE/'new-factors.json')).items()}
for n,fs in extra.items():
 assert prod(q**e for q,e in fs.items())==primitive(n)
 for q in fs:prove(q);assert order(q,n)==n
@lru_cache(None)
def cap(n):
 if n in extra:return 0,list(extra[n])
 r=primitive(n);small=[]
 for a,b in [(n+1,n)]+([(n//2-1,n)] if n%4==0 else []):
  for p in range(a,T+1,b):
   if sieve[p] and gcd(p,r)==p:
    assert order(p,n)==n;small.append(p)
    while r%p==0:r//=p
 # Minimal product of candidate numbers above T, with two independent streams.
 a=(T//n)*n+1
 if a<=T:a+=n
 b=n//2-1
 if b<=T:b+=((T-b)//n+1)*n
 v=1;k=0
 while True:
  if n%4 or a<b:x=a;a+=n
  else:x=b;b+=n
  if v*x>r:break
  v*=x;k+=1
 return k,small

def v2(n):return (n&-n).bit_length()-1

def bound(n,ws):
 W=sum(w for m,w in ws);z=defaultdict(Q)
 for m,w in ws:
  g=gcd(m,n)
  if g==n or (n%4==0 and g==n//2):continue
  z[g]+=Q(w,W*phi[n//g])
 O=E=Q(0)
 for g,a in z.items():
  if g%2:O=max(O,a*min(2,phi[n//g]));continue
  if n%4:E=max(E,a);continue
  j=v2(g);b=v2(n);h=2*g if j==b-1 else g//2 if j==b else g
  E=max(E,a*min(2,phi[n//g]) if h==g else a+z.get(h,0))
 return O+E

def excess(n,p,ws):
 W=sum(w for m,w in ws);d=defaultdict(Q);Z=Q(0)
 for m,w in ws:
  q=n//gcd(m,n)
  if fib(m,p)[0]==0:Z+=Q(w,W)
  for u in range(q):
   if gcd(u,q)==1:d[fib(m*u,p)[0]]+=Q(w,W*phi[q])
 assert sum(d.values())==1 and d[0]==Z
 V=max((a for r,a in d.items() if r),default=Q(0))
 if p!=5:assert V<=bound(n,ws)
 return max(Q(0),V-Z)

def root(n):
 lo,hi=0,n+1
 while hi-lo>1:
  m=(hi+lo)//2
  if m**3<=n:lo=m
  else:hi=m
 return lo

def run(ws):
 W=sum(w for m,w in ws);C=Q(0);short=[];long=[];seen=set(periods)
 for m,w in ws:
  f=fib(m)[0];fac=factorint(f);assert prod(int(p)**e for p,e in fac.items())==f
  assert all(p==2 or p in periods for p in fac)
  C+=Q(w*sum(p!=2 for p in fac),W)
 for p,n in periods.items():
  (short if n<=180 else long).append(excess(n,p,ws))
 B=sum(Q(2*w,W*root(2*(N//m)**2//9)) for m,w in ws)
 scanned=profiles=capacity=0
 for n in range(182,N+1,2):
  if n in excluded:continue
  b=bound(n,ws)
  if b<=B:continue
  scanned+=1;k,small=cap(n)
  for p in small:
   assert p not in seen;seen.add(p);long.append(excess(n,p,ws))
  if k:profiles+=1;capacity+=k;long.extend([b]*k)
 short=sorted(short+[Q(0)]*100,reverse=True);long=sorted(long+[B]*1000,reverse=True)
 rows=[]
 for s in range(100):
  A=C+sum(short[:s]);k=0
  if A>=3:break
  while A+sum(long[:k+1])<3:k+=1
  rows.append([s,k,str(A+sum(long[:k]))])
 return dict(weights=ws,charge=str(C),infinite=str(B),scanned=scanned,profiles=profiles,capacity=capacity,exact_primes=len(seen),table=rows)
out={'inventory':len(periods),'excluded':len(excluded),'factored_periods':len(extra),'new_certified_primes':sum(map(len,extra.values())),'odd':run([[3,9],[6,8],[9,3],[12,4]]),'even':run([[1,14],[2,13],[4,10]])}
assert out==json.load(open(HERE/'result.json'))
print('Exact independent replay agrees:',out['factored_periods'],'periods;',out['new_certified_primes'],'new certified factors;',len(out['odd']['table'])+len(out['even']['table']),'rows.')
