#!/usr/bin/env python3
"""Independent exhaustive 32-clique coverage for the one residual plane orbit."""
from itertools import product
from math import gcd
import json
U=[(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,0,0,0),(3,0,0,0),(5,0,0,0)]
scalar=lambda v:sum(a*167**i for i,a in enumerate(v))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def project(t):return tuple(sum(a*u[i] for a,u in zip(t,U)) for i in range(4))
def subsums(b):
 S=[(0,0,0,0)]
 for x in b:S += [add(y,x) for y in S]
 return S
# A fixed label numbering shared with the producer; exact vector projection, not scalar relation testing.
V=set()
for t in product((-1,0,1),repeat=6):
 if sum(a!=0 for a in t)%2:
  v=project(t);assert scalar(v);V.add(v if scalar(v)>0 else tuple(-a for a in v))
V=sorted(V-set(U),key=scalar);assert len(V)==122
masks={}
for i in range(6):
 S=subsums([v for j,v in enumerate(U) if j!=i]);assert len(set(S))==32
 for x in S:
  for y in S:
   z=sub(x,y);masks[z]=masks.get(z,0)|(1<<i)
A=[0]*len(V)
for i,x in enumerate(V):
 for j,y in enumerate(V[:i]):
  if masks.get(x,0)|masks.get(y,0)|masks.get(add(x,y),0)|masks.get(sub(x,y),0)==63:A[i]|=1<<j;A[j]|=1<<i
assert sum(a.bit_count() for a in A)//2==3862
# Explicit seven-subsets. Their signed sums cannot vanish under a rank-two short-row hypothesis.
templates=[((0,1,2,3),(0,4,5)),((1,2,4,5),(0,4,6)),((0,1,2,3),(0,5,6)),((1,2,3,5),(4,5,12)),((1,2,4,5),(4,6,13)),((1,2,4,5),(4,6,30)),((1,2,3,5),(4,5,35))]
short={project(t) for t in product(range(-3,4),repeat=6)}
for I,J in templates:
 b=[U[i] for i in I]+[V[j] for j in J];S=subsums(b);assert len(set(S))==128
 for x in S:
  for y in S:
   if x==y:continue
   z=sub(x,y);g=gcd(*z);assert g
   z=tuple(a//g for a in z)
   # All four actual parameters are odd. A primitive relation of odd coefficient sum is impossible;
   # otherwise it is a nonzero projection of an original row with all coefficients <= 3.
   assert sum(z)%2 or z in short,(I,J,z)
 print('robust',I,J,[V[j] for j in J])
# Enumerate all 32-cliques rather than the producer's maximal cliques, using explicit color bounds.
count=0;calls=0;covered=[0]*len(templates)
T=[sum(1<<j for j in J) for I,J in templates]
def search(P,C,k):
 global count,calls
 calls+=1
 if not k:
  count+=1
  hits=[i for i,t in enumerate(T) if C&t==t];assert hits, C
  for i in hits:covered[i]+=1
  return
 if P.bit_count()<k:return
 order=[];bounds=[];colors=0;U=P
 while U:
  colors+=1;Q=U
  while Q:
   b=Q&-Q;v=b.bit_length()-1;U^=b;Q=(Q^b)&~A[v];order.append(v);bounds.append(colors)
 for v,ub in zip(reversed(order),reversed(bounds)):
  if ub<k:return
  search(P&A[v],C|(1<<v),k-1);P&=~(1<<v)
search((1<<len(V))-1,0,32)
print('PASS exact 32-cliques',count,'search calls',calls,'witness coverage',covered)
