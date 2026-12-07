"""Independent exact checks of the universal incidence and tensor polar formula."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from pathlib import Path
import json
N=9;tri=list(combinations(range(N),3));left=[sum(1<<j for j in range(6)if (j+1)>>i&1)for i in range(3)];right=[7^(j+1)for j in range(6)]
squares=[]
for i,j in combinations(range(3),2):
 for h,k in combinations(range(6),2):
  v=[left[i]>>h&1,left[i]>>k&1,left[j]>>h&1,left[j]>>k&1]
  if v[0]==v[3]and v[1]==v[2]and v[0]!=v[1]:squares.append([tri.index(x)for x in combinations([i,j,h+3,k+3],3)])
inc=[sum(1<<q for q,s in enumerate(squares)if f in s)for f in range(len(tri))]
assert len(squares)==12 and max(i.bit_count()for i in inc)==2
rng=Random(712)
def raw(v,m):return 1-sum(v[i]for i in range(len(v))if m>>i&1)
def tensor_value(a,b,c,d,cover):
 base=Q(-1)
 for i,m in enumerate(left):
  u,v=raw(c,m),raw(d,m);U,V=max(u,0),max(v,0)
  base+=3*(a[i]+b[i])/2*(U*v+V*u-U*V)
 for i,m in enumerate(right):
  u,v=raw(a,m),raw(b,m);U,V=max(u,0),max(v,0)
  base+=3*(c[i]+d[i])/2*(U*v+V*u-U*V)
 for f in cover:
  i,j,k=tri[f]
  if j<3:base+=6*(a[i]*b[j]+b[i]*a[j])/2*(c[k-3]+d[k-3])/2
  else:base+=6*(a[i]+b[i])/2*(c[j-3]*d[k-3]+d[j-3]*c[k-3])/2
 return base
def evaluate(a,b,c,d,u,v,cover):
 p=[(1-u)*x+u*y for x,y in zip(a,b)]+[(1-v)*x+v*y for x,y in zip(c,d)]
 base=Q(-1)
 for i,m in enumerate(left):
  ell=raw(p[3:],m);s=(1-v)*max(raw(c,m),0)+v*max(raw(d,m),0)
  base+=3*p[i]*(2*s*ell-s*s)
 for i,m in enumerate(right):
  ell=raw(p[:3],m);s=(1-u)*max(raw(a,m),0)+u*max(raw(b,m),0)
  base+=3*p[i+3]*(2*s*ell-s*s)
 return base+6*sum(p[tri[f][0]]*p[tri[f][1]]*p[tri[f][2]]for f in cover)
def midpoint_polar(fn):return 2*fn(Q(1,2))-(fn(Q(0))+fn(Q(1)))/2
for repeat in range(240):
 den=2**rng.randrange(1,6);a,b=([Q(rng.randrange(den+1),den)for _ in range(3)]for _ in range(2));c,d=([Q(rng.randrange(den+1),den)for _ in range(6)]for _ in range(2))
 cover=sorted({rng.choice(sq)for sq in squares})
 direct=midpoint_polar(lambda u:midpoint_polar(lambda v:evaluate(a,b,c,d,u,v,cover)))
 assert direct==tensor_value(a,b,c,d,cover)
 costs=[rng.randrange(100)for _ in tri]
 memo={0:0}
 def best(mask):
  if mask not in memo:
   s=squares[(mask&-mask).bit_length()-1];memo[mask]=min(costs[f]+best(mask&~inc[f])for f in s)
  return memo[mask]
 exact=best(4095);cheap=sum(min(costs[f]for f in s)for s in squares)
 assert cheap<=2*exact
 for start in range(12):
  rem=costs.copy();price=0
  for off in range(12):
   sq=squares[(start+off)%12];pay=min(rem[f]for f in sq);price+=pay
   for f in sq:rem[f]-=pay
  assert price<=exact
out=dict(square_count=12,max_face_incidence=2,exact_tensor_crosschecks=240,independent_pricing_tests=240*13,example_row_masks=left+right)
print(json.dumps(out,sort_keys=True))
