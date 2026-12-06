"""Independent row construction by Fibonacci matrix powers and vectorized capped counts."""
import numpy as np
from collections import defaultdict
from itertools import product
from math import prod
import json

def mat(A,B,p):
 return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2))%p for j in range(2)) for i in range(2))
def fib(n,p):
 A=((1,0),(0,1));B=((1,1),(1,0))
 while n:
  if n&1:A=mat(A,B,p)
  B=mat(B,B,p);n//=2
 return A[0][1]
def factor(n):
 out=[];p=2
 while p*p<=n:
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:out.append(n)
 return out

def group(q,bases,p):
 f=[fib(i,p) for i in range(6*q+2)];assert min(i for i in range(1,6*q+1) if f[i:i+2]==[0,1]) in (2*q,6*q)
 d=defaultdict(int)
 for j,(tb,sb) in enumerate(product(bases,(2,4))):
  for t in range(tb,6*q,6):
   for s in range(sb,6*q,6):
    x=(f[t]**2+f[s])%p;bit=1<<(j*q+t%q);assert not(d[x]&bit);d[x]|=bit
 R=set(d.values())|{0};G=[]
 for r in sorted(R,key=lambda x:(-x.bit_count(),x)):
  if not any(r&s==r for s in G):G.append(r)
 mask=(1<<q)-1
 return sorted(tuple((r>>(j*q))&mask for j in range(4)) for r in G)

def types(hit,dup,j,M):
 free=(hit[:,j]|hit[:,j+1])!=M
 A=(hit[:,j+1]|dup[:,j])!=M;B=(hit[:,j]|dup[:,j+1])!=M
 r=A.astype(np.int32)+2*B.astype(np.int32);r[r==0]=4;r[free]=0
 return r

def count(groups,q):
 # Pairwise prefix/suffix combination; independent from DFS in orientation.cpp.
 split=len(groups)//2
 def halves(gs):
  P=np.array(list(product(*gs)),dtype=np.uint32);h=np.bitwise_or.reduce(P,axis=1);d=np.zeros_like(h)
  for i in range(P.shape[1]):
   for j in range(i):d|=P[:,i]&P[:,j]
  return h,d
 H,D=halves(groups[:split]);K,E=halves(groups[split:]);M=(1<<q)-1
 C=np.zeros(25,dtype=np.int64);step=max(1,100000//len(K))
 for i in range(0,len(H),step):
  a=H[i:i+step,None,:];b=D[i:i+step,None,:];h=(a|K).reshape(-1,4);d=(b|E|(a&K)).reshape(-1,4)
  C+=np.bincount(5*types(h,d,0,M)+types(h,d,2,M),minlength=25)
 return list(map(int,C))
if __name__=='__main__':
 cases=json.load(open('orientation-groups.json'));old=[list(map(int,l.split())) for l in open('orientation-counts.txt')]
 for c,r in zip(cases,old):
  q=c['q'];bases=c['bases'];L=2*fib(q+1,10**30)-fib(q,10**30);P=sorted(set(factor(L)+factor(L*L+3))-{2});assert P==c['primes']
  G=sorted([group(q,bases,p) for p in P],key=len)
  assert sorted(map(sorted,G))==sorted([sorted(map(tuple,g)) for g in c['groups']]);C=count(G,q)
  assert r==[q,*bases,*C] and sum(C)==prod(map(len,G))
  print(q,*bases,*C,flush=True)
