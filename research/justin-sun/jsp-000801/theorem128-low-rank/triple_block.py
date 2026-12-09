#!/usr/bin/env python3
"""Exact rank-two specialization obstruction for the residual {1,3,5} plane."""
from itertools import combinations,product
from math import gcd
import json
B=167
# coordinates (constant, free1, free2, free3), basis first three free
unit=[(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,0,0,0),(3,0,0,0),(5,0,0,0)]
T=list(product((-1,0,1),repeat=6))
scalar=lambda v:sum(x*B**i for i,x in enumerate(v))
label={}
for t in T:
 if sum(x!=0 for x in t)%2:
  v=tuple(sum(x*u[i] for x,u in zip(t,unit)) for i in range(4));z=scalar(v)
  if z<0:v=tuple(-x for x in v);z=-z
  label[z]=v
j=json.load(open('triple_cliques.json'));V=j['vertices'];cliques=j['maximal_cliques']
# Check every even-support signed sum: cannot vanish generically; primitive row must have a representative in the short box.
rows=[t for t in product((-1,0,1),repeat=7) if sum(x!=0 for x in t)%2==0 and any(t) and next(x for x in t if x)>0]
assert {a+3*b+5*c for a,b,c in product(range(-3,4),repeat=3)}==set(range(-27,28))
def robust(v):
 # precheck: a generic subset sum collision would already kill the choice.
 sums={0}
 for a in v:
  x=scalar(a);new={z+x for z in sums}
  if sums&new:return False
  sums|=new
 for t in rows:
  u=tuple(sum(x*w[i] for x,w in zip(t,v)) for i in range(4));g=gcd(*u)
  if not g:return False
  u=tuple(x//g for x in u)
  # all actual parameters odd, so primitive odd-sum equation is also impossible
  if sum(u)%2:continue
  if abs(u[0])>27 or max(map(abs,u[1:]))>3:return False
 return True
cert=[]
for k,C in enumerate(cliques):
 remaining=set(C);found=[]
 # Each 32-subset omits one vertex of a 33-clique. Two witness exterior sets with empty intersection cover all omissions.
 for ext in combinations(sorted(C),3):
  if found and not remaining.intersection(ext): pass
  for inds in combinations(range(6),4):
   v=[unit[i] for i in inds]+[label[V[x]] for x in ext]
   if robust(v):
    if not found or len(remaining.intersection(ext))<len(remaining):
     found.append(dict(basis=inds,exterior=ext));remaining.intersection_update(ext)
    break
  if not remaining:break
 print(k,len(C),len(found),'remaining',sorted(remaining),found,flush=True)
 cert.append(dict(clique=k,witnesses=found,uncovered=sorted(remaining)))
json.dump(cert,open('triple_block_cert.json','w'),indent=2)
