"""Strict-neighbourhood packing and incremental exact price signs on the physical higher Vega."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from explore_full_critical import bits
from verify_partial_exterior_words import graph

def maximal_independent(G,S):
 adj=[S&~(m|1<<j)for j,m in enumerate(G)]
 def go(P,R,X):
  if not P:
   if not X:yield R
   return
  pivot=max(bits(P|X),key=lambda k:(P&adj[k]).bit_count());todo=P&~adj[pivot]
  while todo:
   v=todo&-todo;todo^=v;j=v.bit_length()-1
   yield from go(P&adj[j],R|v,X&adj[j]);P^=v;X|=v
 return sorted(go(S,0,0))

def price_sets(G,S,I):
 masks={G[v]&I for v in bits(S^I)}
 minimal={p for p in masks if not any(q!=p and q&p==q for q in masks)}
 allowed=set()
 for p in masks:
  if min(p.bit_count(),(p^I).bit_count())<2:continue
  if any(a&b==0 and (a|b)&q==(a|b)for a,b in combinations(minimal,2)for q in (p,I^p)):continue
  allowed.add(min(p,p^I))
 return masks,allowed

def signs(G,S,I):
 masks,allowed=price_sets(G,S,I)
 if not allowed:return
 keys=sorted({min(p,I^p)for p in masks if min(p.bit_count(),(p^I).bit_count())>=2})
 pair={p:-1 if p.bit_count()<=1 else 1 for p in masks if min(p.bit_count(),(p^I).bit_count())<=1}
 def fits(p,c):
  for q,v in pair.items():
   if p==q:continue
   if p&q==p and (v<c or v==c==0):return False
   if p&q==q and (v>c or v==c==0):return False
  return True
 def go(k,choice):
  if k==len(keys):
   if 0 not in choice:return
   low=sum(1<<x for x in bits(S^I)if pair[G[x]&I]<0)
   tied=sum(1<<x for x in bits(S^I)if pair[G[x]&I]==0)
   if tied:yield tuple(choice),keys,low,tied
   return
  p=keys[k]
  for c in (-1,0,1):
   if c==0 and p not in allowed:continue
   if not fits(p,c)or not fits(p^I,-c):continue
   pair[p]=c;pair[p^I]=-c
   yield from go(k+1,choice+[c])
   del pair[p];del pair[p^I]
 yield from go(0,[])
def canonical(d):
 assert d>=2;w=(0,1,2)*(d-1)+(0,1)
 return [sum(1<<j for j in a) for a in graph(w,255)]
if __name__=='__main__':
 import sys
 for d in map(int,sys.argv[1:]):
  G=canonical(d);s=(1<<len(G))-1;mx=maximal_independent(G,s);tally=Counter()
  for i in mx:tally[sum(1 for _ in signs(G,s,i))]+=1
  print(d,len(mx),sorted(tally.items()),sum(n*k for n,k in tally.items()),flush=True)
