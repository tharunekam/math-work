from math import isqrt,gcd,prod
import json
Q=[5,7,11,13,17,19]
W=360360
maxB=2*19**9
sieve=bytearray(b'\1')*(isqrt(maxB)+1)
sieve[:2]=b'\0\0'
for i in range(2,isqrt(len(sieve)-1)+1):
 if sieve[i]: sieve[i*i::i]=b'\0'*((len(sieve)-1-i*i)//i+1)
primes=[i for i,b in enumerate(sieve) if b]
def factor(m):
 f={}
 for p in primes:
  if p*p>m:break
  while m%p==0:f[p]=f.get(p,0)+1;m//=p
 if m>1:f[m]=1
 return f
def max_tau(B):
 best=(1,1); nodes=0
 def visit(i,e,n,t):
  nonlocal best,nodes
  nodes+=1
  if t>best[0]:best=t,n
  p=primes[i]
  for k in range(1,e+1):
   n*=p
   if n>B:break
   visit(i+1,k,n,t*(k+1))
 visit(0,B.bit_length(),1,1)
 return *best,nodes
def row(q):
 B=2*q**((q-1)//2); T=2*q+2; M,w,nodes=max_tau(B-1)
 f={}; cap=0; arg=0; d=1
 def get(d):
  if d not in f:f[d]=factor(B-d)
  return f[d]
 while d<B and d*max(cap+1,3)<=2*M-T:
  t=prod(v+1 for v in get(d).values()); u=(2*t-T)//d
  if u>cap:cap=u;arg=d
  d+=1
 checked=d-1
 # When cap<3 no odd prime is eligible; all rows here have cap>=3.
 assert cap>=3
 def witness(strict):
  for p in reversed([p for p in primes if 3<=p<=cap and p!=q]):
   for d in range(1,min(B-1,(2*M-T)//p)+1):
    factors=get(d); e=factors.get(p,0); t=prod(v+1 for v in factors.values()); actual=t//(e+1)*(e+2)
    if actual>=T+p*d+strict:return [p,d,actual]
  return None
 g=gcd(B,W); mod=W//g; residue=(-2*q//g*pow(B//g,-1,mod))%mod
 assert residue>max(cap,T-2) and gcd(residue,mod)==1
 return dict(q=q,B=B,T=T,M=M,maximizer=w,nodes=nodes,cap=cap,arg=arg,checked=checked,tie_or_excess=witness(0),strict_excess=witness(1),modulus=mod,residue=residue)
print(json.dumps([row(q) for q in Q],separators=(',',':')))
