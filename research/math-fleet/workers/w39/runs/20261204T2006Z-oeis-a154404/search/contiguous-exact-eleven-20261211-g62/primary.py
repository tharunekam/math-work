# W39 generation 62: disjoint interval; 15 distinct prime summands.
# Adapted from generation 45 primary.py, blob b9de4c588d06d2c00425513d76a9cfeb9379f4a0.
import math,json,collections
import numpy as np
LO=50014262730753; N=1<<20; HI=LO+N-1; W=1<<29; K=15; SH=1<<20
f=[1,2]
while f[-1]+f[-2]<=HI-3:f.append(f[-1]+f[-2])
c=[1]
while True:
 t=len(c);v=c[-1]*2*(2*t+1)//(t+2)
 if v>HI-3:break
 c.append(v)
h=sorted({a+b for a in f for b in c if a+b<=HI-3});root=math.isqrt(HI)
sieve=np.ones(root+1,dtype=np.bool_);sieve[:2]=False
for q in range(2,math.isqrt(root)+1):
 if sieve[q]:sieve[q*q::q]=False
primes=np.flatnonzero(sieve)[1:];base=LO-W
p=np.ones((N+W)//2,dtype=np.bool_)
assert base%2==1 and base>root
for q0 in primes:
 q=int(q0);m=((base+q-1)//q)*q
 if m%2==0:m+=q
 p[(m-base)//2::q]=False
def isprime(n):
 if n<3 or n%2==0:return False
 for a in (3,5,7,11,13,17,19,23,29,31,37):
  if n%a==0:return n==a
 d=n-1;k=0
 while d%2==0:d//=2;k+=1
 for a in (2,3,5,7,11,13,17,19,23,29,31,37):
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for _ in range(k-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
stats=collections.Counter();low=[];fast=[]
with open('primary-fallback.tsv','w') as out:
 for e in (0,1):
  hs=[d for d in h if d%2==e];ds=[d for d in hs if d<=W];fast.append(len(ds));cnt=np.zeros(N//2,dtype=np.uint16)
  for d in ds:
   a=(W+e-d)//2;assert base+2*a==LO+e-d
   cnt+=p[a:a+N//2]
  for i0 in np.flatnonzero(cnt<K):
   i=int(i0);n=LO+2*i+e;witness=[]
   for d in hs:
    if d>n-3:break
    v=n-d
    if (bool(p[(v-base)//2]) if d<=W else isprime(v)):
     witness.append(d)
     if len(witness)==K:break
   out.write('\t'.join(map(str,[n,len(witness),*witness]))+'\n');stats[(n-LO)//SH]+=1
   if len(witness)<K:low.append((n,len(witness)))
print(json.dumps(dict(lo=LO,hi=HI,N=N,W=W,K=K,shard_size=SH,shifts=len(h),fib=len(f),cat=len(c),base_primes=len(primes)+1,fast=fast,fallbacks=sum(stats.values()),shards=[dict(lo=LO+i*SH,hi=LO+(i+1)*SH-1,fallbacks=stats[i]) for i in range(N//SH)],low=low),sort_keys=True))
assert len(low)==5 and min(k for _,k in low)==11
