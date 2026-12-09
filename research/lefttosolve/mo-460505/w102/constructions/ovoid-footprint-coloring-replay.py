from itertools import product,combinations
from functools import lru_cache
V=list(product(range(3),repeat=4)); z=(0,)*4
norm=lambda x: tuple(a*next(t for t in x if t)%3 for a in x)
P=sorted({norm(x) for x in V if x!=z}); O={tuple(map(int,s)) for s in '1000 0100 0010 0001 0111 1011 1102 1120 1212 1221'.split()}; assert O<=set(P)
N=sorted(set(P)-O); idx={x:i for i,x in enumerate(N)}
lines={tuple(sorted([a,b,norm(tuple((x+y)%3 for x,y in zip(a,b))),norm(tuple((x-y)%3 for x,y in zip(a,b)))])) for a,b in combinations(P,2)}
assert len(lines)==130
ls={i:[] for i in range(3)}
for l in sorted(lines):
 n=sum(1<<idx[x] for x in l if x in idx);ls[len(l)-n.bit_count()].append(n)
adj=[[] for _ in N]
for e in ls[2]:
 for i in range(30):
  if e>>i&1:adj[i].append(e)
@lru_cache(None)
def count(mask):
 if not mask:return 1
 i=(mask&-mask).bit_length()-1
 return sum(count(mask^e) for e in adj[i] if mask&e==e)
full=(1<<30)-1
print({k:len(v) for k,v in ls.items()})
print('perfect',count(full)); print('external',[(m,count(full^m)) for m in ls[0]])
print('tangent distribution',sorted({sum(count(full^m^(1<<i)) for i in range(30) if not m>>i&1) for m in ls[1]}))
print('two missing distribution',sorted({count(full^(1<<i)^(1<<j)) for i,j in combinations(range(30),2)}))
import networkx as nx
G=nx.Graph();G.add_nodes_from(range(30));G.add_edges_from(tuple(i for i in range(30) if e>>i&1) for e in ls[2]); print('components',[len(c) for c in nx.connected_components(G)],'bipartite',nx.is_bipartite(G),'degrees',set(dict(G.degree()).values())); print('two missing counts',__import__('collections').Counter(count(full^(1<<i)^(1<<j)) for i,j in combinations(range(30),2)))
for m in ls[1][:1]:
 print('tangent vertices',[N[i] for i in range(30) if m>>i&1])
