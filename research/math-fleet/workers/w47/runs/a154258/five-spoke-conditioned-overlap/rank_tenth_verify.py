"""Independent replay of 20 refined ranks: Fibonacci recurrence, numpy AP sieve, gcd blocks."""
from itertools import combinations
from math import prod,isqrt,gcd
from functools import lru_cache
from sympy import primerange
import numpy as np
import re
J=10_000_000
@lru_cache(None)
def luc(n):
 a,b=2,1
 for _ in range(n):a,b=b,a+b
 return a

def prim(S,m):
 a=b=1
 for k in range(len(S)+1):
  for T in combinations(S,k):
   if (len(S)-k)%2:b*=luc(m*prod(T))
   else:a*=luc(m*prod(T))
 q,r=divmod(a,b);assert not r;return q
P=list(map(int,primerange(2,2_000_000)))
seen=set();blocks=nc=0
for line in open('rank_tenth.log'):
 s=tuple(map(int,line.split(' [')[0].strip(',').split(',')));assert s not in seen;seen.add(s)
 pieces=re.findall(r'\[([^]]*)\] (\d+) (\d+) (\d+) (\d+)',line);assert len(pieces)==2
 n=prim(s,1);m,rem=divmod(prim(s,3),n);assert not rem
 ranks=[]
 for E,N,(fs,cut,k,last,bits) in zip((1,3),(n,m),pieces):
  cut,k,last,bits=map(int,(cut,k,last,bits));found=[int(p) for p in fs.strip(',').split(',') if p];h=2*E*prod(s);L=(last-1)//h
  assert h*L+1==last and L>J and P[-1]>isqrt(last)
  a=np.ones(L+1,dtype=np.bool_);a[0]=False
  for p in P:
   if p*p>last:break
   if h%p==0:continue
   j=(-pow(h,-1,p))%p
   a[j::p]=False
   if (p-1)%h==0 and 0<(p-1)//h<=L:a[(p-1)//h]=True
  a[np.flatnonzero(a)[((h*np.flatnonzero(a)+1)%5!=1)&((h*np.flatnonzero(a)+1)%5!=4)]]=False
  cs=(h*np.flatnonzero(a)+1).tolist();nc+=len(cs)
  assert len(cs)==cut+k+1 and cs[-1]==last and cs[cut-1]<=h*J+1<cs[cut]
  assert found==sorted(set(found)) and set(found)<=set(cs[:cut])
  for p in found:
   assert N%p==0
   while N%p==0:N//=p
  assert N.bit_length()==bits
  for i in range(0,cut,2048):
   assert gcd(N,prod(cs[i:min(i+2048,cut)]))==1;blocks+=1
  z=prod(cs[cut:-1]);assert z<=N<z*last
  ranks.append(len(found)+k)
 assert list(map(int,line.split(' R ')[1].split()))==ranks+[sum(ranks)]
assert seen==set(combinations((13,19,23,29,31),3))
print('PASS',len(seen)*2,'rank caps,',nc,'candidates,',blocks,'GCD blocks')
