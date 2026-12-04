"""Construct complete 4-cliques, hence full squares, from all positive pivot normalizations of archived taxicabs."""
from pathlib import Path
import json,sys
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations
here=Path(__file__).resolve().parent;root=here.parent
sys.path.insert(0,str(root));from verify_cube_witness import verify
edges={};sources=Counter()
def taxicab(a,b,c,d,kind):
 assert a**3+b**3==c**3+d**3 and min(a,b,c,d)>0
 if len({a,b,c,d})<4:return
 sources[kind]+=1
 for base,rem,x,y in [(a,b,c,d),(b,a,c,d),(c,d,a,b),(d,c,a,b)]:
  u,v,w=x/base,y/base,rem/base
  assert u**3+v**3-1==w**3 and len({u,v,w,F(1)})==4
  k=tuple(sorted((u,v)))
  if k in edges:assert edges[k]==w
  else:edges[k]=w
for l in (root/'edges-3000.tsv').read_text().splitlines()[1:]:
 a,b,c,d,e,f=map(int,l.split());taxicab(F(a,b),F(c,d),F(e,f),F(1),'previous_normalized')
groups=defaultdict(list)
for l in (root/'line_sum/sum_atlas4000.tsv').read_text().splitlines():
 d,x,y,s=map(int,l.split());groups[d].append((F(x,s),F(y,s)))
for rows in groups.values():
 for (a,b),(c,d) in combinations(rows,2):taxicab(a,b,c,d,'positive_pair_atlas')
adj=defaultdict(set)
for x,y in edges:adj[x].add(y);adj[y].add(x)
def w(x,y):return edges[tuple(sorted((x,y)))]
tris=[];four=0;wins=[]
for (a,b),v in edges.items():
 for c in adj[a]&adj[b]:
  if c<=b:continue
  tris.append([str(x) for x in (a,b,c)])
  for d in adj[a]&adj[b]&adj[c]:
   if d<=c:continue
   four+=1
   if len({F(1),a,b,c,d,*(w(x,y) for x,y in combinations((a,b,c,d),2))})<11:continue
   grid=[[w(c,d),a,b],[w(a,b),c,d],[F(1),w(b,d),w(a,c)]]
   wins.append(verify(dict(kind='semimagic_roots',roots=[[str(x) for x in row] for row in grid])))
o=dict(source_counts=dict(sources),vertices=len(adj),edges=len(edges),edge_chambers=dict(Counter(sum(x>1 for x in e) for e in edges)),triangles=tris,four_cliques=four,verified_grids=wins,scope='All four pivot normalizations of the two stated finite positive taxicab catalogs; graph not the full rational graph.')
(here/'eleven_cube_atlas.json').write_text(json.dumps(o,indent=2)+'\n');print(len(adj),len(edges),len(tris),four,len(wins))
