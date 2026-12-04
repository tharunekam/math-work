#!/usr/bin/env python3
from itertools import product
import time
base=167
b=(base,base**2,base**3,1,3,5)
T=list(product((-1,0,1),repeat=6)); dot=lambda v:sum(x*y for x,y in zip(v,b))
V=sorted({abs(dot(v)) for v in T if sum(x!=0 for x in v)%2}-{abs(x) for x in b})
S=[{dot(v) for v in T if v[i]==0} for i in range(6)]
A=[0]*len(V)
for i,x in enumerate(V):
 for j in range(i):
  y=V[j]
  if all(x in s or y in s or x+y in s or x-y in s for s in S):A[i]|=1<<j;A[j]|=1<<i
print('n',len(V),'edges',sum(a.bit_count() for a in A)//2,flush=True)
# enumerate maximal cliques of size >=32 (each 32-clique extends to maximal one)
count=0; nodes=0; examples=[];start=time.time()
def bron(R,P,X):
 global count,nodes
 nodes+=1
 if len(R)+P.bit_count()<32:return
 if not P and not X:
  count+=1
  examples.append(tuple(R))
  if count%1000==0:print('max cliques',count,'nodes',nodes,'seconds',time.time()-start,flush=True)
  return
 U=P|X;pivot=-1;best=-1
 while U:
  bit=U&-U;U^=bit;i=bit.bit_length()-1;k=(P&A[i]).bit_count()
  if k>best:pivot=i;best=k
 Q=P&~A[pivot]
 while Q:
  bit=Q&-Q;Q^=bit;i=bit.bit_length()-1
  bron(R+[i],P&A[i],X&A[i]);P^=bit;X|=bit
bron([], (1<<len(V))-1,0)
print('final',count,nodes,time.time()-start,flush=True)
import json
json.dump(dict(basis=b,vertices=V,maximal_cliques=examples),open('triple_cliques.json','w'))
