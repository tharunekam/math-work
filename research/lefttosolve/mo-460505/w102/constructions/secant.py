from itertools import combinations
from collections import Counter
from functools import lru_cache
import networkx as nx
from math import comb
N=81
V=[tuple((x//3**i)%3 for i in range(4)) for x in range(N)]
idx={v:i for i,v in enumerate(V)}
neg=[idx[tuple(-a%3 for a in v)] for v in V]
rep=[min(x,neg[x]) for x in range(N)]
P=[x for x in range(1,N) if rep[x]==x]
def add(x,y):return idx[tuple((a+b)%3 for a,b in zip(V[x],V[y]))]
def ext(x,y):return rep[add(x,y)],rep[add(x,neg[y])]
E={tuple(sorted((x,y))):ext(x,y) for x,y in combinations(P,2)}
def other(x,y):return E[tuple(sorted((x,y)))]
# All caps with fixed basis; each spanning cap is equivalent to one of these.
def gen(seed):
 forbidden=set(seed)
 for x,y in combinations(seed,2):forbidden.update(other(x,y))
 def rec(S,available):
  yield S
  for i,x in enumerate(available):
   F=set()
   for y in S:F.update(other(x,y))
   yield from rec(S+(x,),[y for y in available[i+1:] if y not in F])
 return rec(tuple(seed),[x for x in P if x not in forbidden])
def match(edges):
 g=nx.Graph();g.add_edges_from(edges)
 return len(nx.max_weight_matching(g,maxcardinality=True))
for a,seed in [(0,(1,3,9,27)),(1,(1,3,9,13,27))]:
 counts=Counter(); maxes={}; witnesses={}
 for S in gen(seed):
  n=len(S);counts[n]+=1
  if a: edges=[other(x,y) for x in S[:4] for y in S[4:]]
  else: edges=[other(x,y) for x,y in combinations(S,2)]
  # cheap upper bound
  if min(len(edges),len(set(sum((list(e) for e in edges),[])))//2)<=maxes.get(n,-1):continue
  m=match(edges)
  if m>maxes.get(n,-1):maxes[n]=m;witnesses[n]=S
 print(a,dict(sorted(counts.items())),dict(sorted(maxes.items())),witnesses,flush=True)
