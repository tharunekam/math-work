"""Enumerate the 81-vertex full F3 × F3 lift and exhaustively check each two-edge path."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
points=list(product(range(3),repeat=2))
vertices=list(product(points,repeat=2))
def index(v):
 (a,b),(c,d)=v
 return 27*a+9*b+3*c+d
def color(x):return sum(x)%3
edges=set()
for a,x in vertices:
 for b in points:
  if color(a)==color(b):continue
  y=tuple((s*t-u)%3 for s,t,u in zip(a,b,x))
  u,v=sorted((index((a,x)),index((b,y))))
  assert u!=v
  edges.add((u,v))
neigh={i:set() for i in range(81)}
for i,j in edges:neigh[i].add(j);neigh[j].add(i)
paths=Counter(tuple(sorted(pair)) for neighbors in neigh.values() for pair in combinations(neighbors,2))
assert set(map(len,neigh.values()))=={6} and len(edges)==243 and sum(paths.values())==1215
assert max(paths.values())==1
here=Path(__file__).resolve().parent
data=''.join(f'{u},{v}\n' for u,v in sorted(edges)).encode()
(here/'edges-81.csv').write_bytes(b'u,v\n'+data)
checks=[]
for r in range(2,501):
 for s in range(2,r+1):
  q=r*s
  if q>500:break
  k=(q+2)//2+1
  pair=r<q and q+s<2*k
  triple=2*r<q and q+3*s<3*k
  if not(pair or triple):checks.append((q,r,s,k))
assert checks==[(9,3,3,6)]
record={'vertices':len(vertices),'edges':len(edges),'degree':6,'distinct_two_edge_paths':len(paths),
 'common_neighbors_maximum':max(paths.values()),'all_factor_obstructions_through_500':checks,
 'all_graph_edges_sha256':sha256((here/'edges-81.csv').read_bytes()).hexdigest(),
 'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
(here/'enumeration.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
