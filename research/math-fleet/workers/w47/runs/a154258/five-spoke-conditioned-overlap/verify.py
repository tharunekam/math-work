"""Independent certificate replay: direct divisibility scan, trial primality, full leaf triple count.
No imports from the generator or earlier five-spoke code. Stdlib only.
"""
import sys
sys.set_int_max_str_digits(0)
from itertools import combinations,product
from math import prod,isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
import ast,json
V=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(0,2),(2,2),(4,2))
def subsets(v):return [s for k in range(len(v)+1) for s in combinations(v,k)]
# direct Lucas recurrence, computed on demand, independent of doubling generator
@lru_cache(None)
def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a
def quot(S,m):
 a=b=1
 for E in subsets(S):
  if (len(S)-len(E))%2:b*=luc(m*prod(E))
  else:a*=luc(m*prod(E))
 q,r=divmod(a,b);assert r==0
 return q
def Nvalues(S):
 a=quot(S,1);b,r=divmod(quot(S,3),a);assert r==0
 return a,b
# Generate trial divisors independently via trial division of odd integers, once.
# Largest candidate is < 6*23*29*31*15000+1 < 2^31.
P=[2]
for i in range(3,50001,2):
 if all(i%p for p in P if p*p<=i):P.append(i)
def prime(n):
 if n<2:return False
 for p in P:
  if p*p>n:return True
  if n%p==0:return False
 for d in range(P[-1]+2,isqrt(n)+1,2):
  if n%d==0:return False
 return True
# Check rank certificates independently: all candidate divisors through J,
# then multiply the actual smallest eligible primes beyond J through the claimed cutoff.
raw=json.load(open('ranks.json')); R={}; scanned=0;trial_candidates=0
for S in sorted((ast.literal_eval(k) for k in raw),key=lambda s:(len(s),s)):
 D=prod(S);RR=raw[str(S)]; rsum=0
 for m,N,row in zip((1,3),Nvalues(S),RR):
  rank,found,k,bits,J,zstr,last=row;h=2*m*D
  assert J==(100000 if len(S)==2 else 10000)
  R0=N;actual=[]
  for j in range(1,J+1):
   for p in (h*j-1,h*j+1):
    scanned+=1
    if R0%p==0 and prime(p):
     actual.append(p)
     while R0%p==0:R0//=p
  assert actual==found and R0.bit_length()==bits and rank==len(found)+k
  z=1;num=0;done=False
  for j in range(J+1,last//h+2):
   for p in (h*j-1,h*j+1):
    trial_candidates+=1
    if not prime(p):continue
    if p==last:
     assert num==k and z==int(zstr) and z<=R0<z*p
     done=True;break
    assert p<last
    z*=p;num+=1
   if done:break
  assert done;rsum+=rank
 R[S]=rsum
print('PASS rank bounds',2*len(R),'direct candidate divisibility checks',scanned,'tail candidates independently trial-tested',trial_candidates,flush=True)
# Reconstruct exact singleton factorizations and upper orbit incidence.
def factors(n):
 out=[]
 for p in P:
  if p*p>n:break
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
 if n>1:
  d=P[-1]+2
  while d*d<=n:
   if n%d==0:
    assert prime(d);out.append(d)
    while n%d==0:n//=d
   d+=2
  if n>1:assert prime(n);out.append(n)
 return out
def fib(n,p):
 a,b=0,1
 for _ in range(n):a,b=b,(a+b)%p
 return a

def period_divides(T,p):
 a,b=0,1
 for _ in range(T):a,b=b,(a+b)%p
 return (a,b)==(0,1)
def exact_period(q,m,p):
 T=2*m*q
 return period_divides(T,p) and all(not period_divides(T//r,p) for r in ((2,q) if m==1 else (2,3,q)))
A={}
for q in V:
 fs=[[(m,p) for p in factors(N) if exact_period(q,m,p)] for m,N in zip((1,3),Nvalues((q,)))]
 for b in BASES:
  h=0
  for m,p in sum(fs,[]):
   counter=Counter((fib(b[0]+6*i,p)+fib(b[1]+6*j,p)**2)%p for i,j in product(range(q),repeat=2))
   h+=max(counter.values())
  A[b,q]=q-h//q
print('PASS independent exact singleton factorizations and full orbit maxima',len(A),flush=True)
# Exhaustively enumerate all three private-digit sizes, once per leaf triple and alphabet.
@lru_cache(None)
def threshold(L,a):
 x,y,z=a;k,l,m=(R[S] for S in combinations(L,2));d=x*y*z
 for i,j,h in product(range(x+1),range(y+1),range(z+1)):
  if i*j*h<=k*h+l*j+m*i:
   d=min(d,(x-i)*y*z+(y-j)*x*z+(z-h)*x*y)
 return F(d,x*y*z)

data=json.load(open('conditional_receipts.json'));seen=set();min_good={b:999 for b in BASES};min_margin={b:None for b in BASES};min_complement={b:None for b in BASES}
for row in data:
 b,U,C=map(tuple,(row['base'],row['U'],row['C']));assert b in BASES and U in list(combinations(V,5)) and C in list(combinations(U,2))
 assert (b,U,C) not in seen;seen.add((b,U,C));a=dict(zip(U,row['alphabet']));assert all(0<a[q]<=A[b,q] for q in U)
 L=tuple(q for q in U if q not in C);T=tuple(q for q in V if q not in U)
 M=a[C[0]]*a[C[1]]-R[C]
 cost=F(0)
 for q in L:
  S=tuple(sorted((C[0],q)));J=tuple(sorted((C[1],q)));K=tuple(sorted((*C,q)))
  cost+=F(R[S]*a[C[1]]+R[J]*a[C[0]]+R[K],a[q])
 th=threshold(L,tuple(a[q] for q in L));margin=th*M-cost;good=M-int(cost//th)
 assert (M,cost,th,margin,good)==(row['M'],F(row['B']),F(row['threshold']),F(row['margin']),row['good']) and good>0
 comp=1-sum(F(R[S],prod(A[b,q] for q in S)) for S in subsets(T) if len(S)>=2)
 assert comp>=F(row['complement'])>0
 min_good[b]=min(min_good[b],good);min_margin[b]=margin if min_margin[b] is None else min(min_margin[b],margin);min_complement[b]=F(row['complement']) if min_complement[b] is None else min(min_complement[b],F(row['complement']))
assert len(seen)==5*56*10
print('PASS exhaustive private-size triples',threshold.cache_info().currsize,'distinct cached leaf/alphabet cases;',len(seen),'component/core/base cases',flush=True)
print('Minimum good core counts',min_good)
print('Minimum conditional margins',min_margin)
print('Minimum complement escape bounds',min_complement)
