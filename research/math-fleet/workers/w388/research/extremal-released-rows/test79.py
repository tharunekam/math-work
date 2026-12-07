"""Finite projections of the 22-prime Ziller–Morack witness. Requires NumPy."""
from pathlib import Path
from itertools import combinations
import json,numpy as np,hashlib,sys
p=Path(sys.argv[1]);rs=json.loads(p.read_bytes())['residues'];h=199
masks=[sum(1<<i for i,(q,a) in enumerate(rs) if n%q==a) for n in range(1,h+1)]
assert min(masks)>0
stock=np.bincount(masks,minlength=1<<len(rs)).astype(np.int16)
card=np.zeros_like(stock,dtype=np.int8)
for i in range(len(rs)):
 part=stock.reshape(-1,2,1<<i);part[:,1,:]+=part[:,0,:]
 block=card.reshape(-1,2,1<<i);block[:,1,:]=1+block[:,0,:]
d=stock-card;assert min(d)==0
def sets(z):
 return [i for i in range(len(rs)) if z>>i&1]
tight=[]
for mask in np.flatnonzero(d==0):
 inds=sets(int(mask));u=[n+1 for n,t in enumerate(masks) if t&~mask==0]
 for i in inds:
  q=rs[i][0];image={n%q for n in u}
  assert len(image)==len(u) and not image.intersection({0,(h+1)%q})
 tight.append(dict(rows=[rs[i][0] for i in inds],residual=u))
badpairs=0;kone=int((d==1).sum());maxedges=0
for mask in np.flatnonzero(d==1):
 inds=sets(int(mask));u=[n+1 for n,t in enumerate(masks) if t&~mask==0]
 for edge in [0,h+1]:
  es=[(rs[i][0],a,b) for i in inds for a,b in combinations(u+[edge],2) if (a-b)%rs[i][0]==0]
  maxedges=max(maxedges,len(es))
  for (q,a,b),(r,c,e) in combinations(es,2):
   if q!=r and len({a,b,c,e})==4:badpairs+=1
assert badpairs==0
print(json.dumps(dict(scope='All released subsets of one published extremal cover at 79',input_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),total_subsets=len(d),tight_sets=tight,one_surplus_count=kone,largest_one_surplus_edge_count=maxedges,disjoint_distinctly_colored_edge_pair_violations=badpairs),indent=2))
