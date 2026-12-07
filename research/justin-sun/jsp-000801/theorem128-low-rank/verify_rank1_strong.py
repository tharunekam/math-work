#!/usr/bin/env python3
"""Independent exact rank <= 1 clique bound; quotient tuples, subset-sum differences."""
import itertools as it,math
from functools import lru_cache

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def subsums(b):
 s=[(0,)*len(b[0])]
 for v in b:s += [add(x,v) for x in s]
 return s

def rows():
 yield (0,)*6
 yield from sorted({tuple(sorted(r)) for r in it.product(range(4),repeat=6) if max(r)>=2 and sum(r)%2==0 and math.gcd(*r)==1})

def graph(r):
 m=5 if any(r) else 6;e=r[-1] if any(r) else 1
 b=[tuple(e if i==j else 0 for i in range(m)) for j in range(m)]
 if any(r):b.append(tuple(-r[i] for i in range(m)))
 assert len(set(subsums(b)))==64
 can=lambda v:max(v,neg(v))
 V=set()
 for k in (1,3,5):
  for I in it.combinations(range(6),k):
   for s in it.product((-1,1),repeat=k):V.add(can(tuple(sum(t*b[i][j] for t,i in zip(s,I)) for j in range(m))))
 V=sorted(V-{can(v) for v in b});assert (0,)*m not in V
 masks={}
 for i in range(6):
  S=subsums([v for j,v in enumerate(b) if j!=i])
  for x in S:
   for y in S:
    z=sub(x,y);masks[z]=masks.get(z,0)|(1<<i)
 A=[0]*len(V)
 for i,x in enumerate(V):
  for j,y in enumerate(V[:i]):
   if masks.get(x,0)|masks.get(y,0)|masks.get(add(x,y),0)|masks.get(sub(x,y),0)==63:A[i]|=1<<j;A[j]|=1<<i
 return A

def no_clique(A,target):
 calls=0
 @lru_cache(None)
 def has(P,k):
  nonlocal calls;calls+=1
  if k<=0:return True
  if P.bit_count()<k:return False
  # Greedily partition into independent classes, without relying on the producer's ordering.
  U=P;n=0
  while U:
   n+=1
   if n>=k:break
   Q=U
   while Q:
    b=Q&-Q;i=b.bit_length()-1;U^=b;Q=(Q^b)&~A[i]
  if n<k:return False
  candidates=[i for i in range(len(A)) if (P>>i)&1]
  v=max(candidates,key=lambda i:(P&A[i]).bit_count())
  return has(P&A[v],k-1) or has(P&~(1<<v),k)
 result=not has((1<<len(A))-1,target)
 return result,calls

def main():
 total=0
 for r in rows():
  A=graph(r);ok,calls=no_clique(A,27);assert ok,r;total+=calls
  print(''.join(map(str,r)),len(A),sum(x.bit_count() for x in A)//2,calls)
 print('PASS all 32 cases: no 27-clique; total calls',total)
if __name__=='__main__':main()
