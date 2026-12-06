"""Independent finite incidence verification: matrix doubling and sorted multisets."""
import json,sys
from math import isqrt,prod
from pathlib import Path
from itertools import groupby
import numpy as np
sys.path.insert(0,'prior')
from rank15 import done as pocklington
from verify_mixed_pair_cert_min import done as mixed
J=json.load(open('partial_incidence.json'))

def fib(n,p):
 a,b=0,1
 for bit in bin(n)[2:]:
  c=a*(2*b-a)%p;d=(a*a+b*b)%p
  a,b=(c,d) if bit=='0' else (d,(c+d)%p)
 return a,b

def exact_period(p,S,m):
 D=prod(S);h=2*m*D;assert fib(h,p)==(0,1)
 for q in [2,*S,*([3] if m==3 else [])]:assert fib(h//q,p)!=(0,1)

def prime(p):
 if p in pocklington or p in mixed:return
 assert p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2)),p

def largest(A,B,T,p):
 if p<2**62:
  a=(np.array(A,dtype=np.int64)[:,None]+np.array(T,dtype=np.int64)[None,:]).ravel()%p
  b=(np.array(B,dtype=np.int64)[:,None]+np.array(T,dtype=np.int64)[None,:]).ravel()%p
  def f(x):return int(np.unique(x,return_counts=True)[1].max())
  return [f(a),f(b),f(np.concatenate((a,b)))]
 a=sorted((x+y)%p for x in A for y in T);b=sorted((x+y)%p for x in B for y in T)
 def f(x):return max(sum(1 for _ in g) for _,g in groupby(x))
 return [f(a),f(b),f(sorted(a+b))]
checks=0;primes=0
for row in J:
 S=row['S'];D=prod(S);P=set()
 if len(sys.argv)>1 and S!=[29,31]:continue
 for item in row['rows']:
  p,m,whole,*partial=item;assert p not in P;P.add(p);prime(p);exact_period(p,S,m);primes+=1
  A=[fib(s,p)[0] for s in range(2,6*D,6)];B=[fib(s,p)[0] for s in range(4,6*D,6)]
  for base in range(6):
   T=[(t,pow(fib(t,p)[0],2,p)) for t in range(base,6*D,6)]
   assert largest(A,B,[v for _,v in T],p)==whole[base],(S,p,base)
   checks+=2*D*D
   if len(S)==2:
    for free in S:
     fixed=D//free;M=[0,0,0]
     for a in range(fixed):
      v=[x for t,x in T if t%fixed==a];assert len(v)==free
      M=list(map(max,zip(M,largest(A,B,v,p))));checks+=2*D*free
     assert M==partial[0][str(free)][base],(S,p,base,free,M)
 if len(S)==1:
  # Exhaustiveness: the odd singleton state periods divide 6q, hence L_(3q).
  q=S[0];L=2*fib(q,10**100)[1]-fib(q,10**100)[0];N=L*(L*L+3)
  for p in P|{2}:
   while N%p==0:N//=p
  assert N==1,(q,N)
 print('verified',S,len(P),flush=True)
print('primes',primes,'ordered (s,t) cells across three projections',checks,flush=True)
