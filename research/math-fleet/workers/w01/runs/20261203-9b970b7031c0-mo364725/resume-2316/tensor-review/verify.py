"""Integer split certificate, exhaustive within-circuit checks, and modular spanning bounds."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

D=Path(__file__).resolve().parent
grid=list(product(range(4),repeat=2))
def mat(r,c,f):return [[f(i,j) for j in range(c)] for i in range(r)]
def unit(i,j):return int(i==j)
def tr(a):return list(map(list,zip(*a)))
def neg(a):return [[-v for v in row] for row in a]
def mul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def hor(a,b):return [x+y for x,y in zip(a,b)]
def pos(k):return 1 if k=='+' else -1 if k=='-' else 0
P,Q=[[[pos(k) for k in s] for s in rows] for rows in [('++++','+-+-','++--','+--+'),('+--0','++0+','+0+-','0-++')]]
U=mat(16,16,lambda i,j:P[grid[i][0]][grid[j][0]]*unit(grid[i][1],grid[j][1]))
V=mat(16,16,lambda i,j:unit(grid[i][0],grid[j][0])*Q[grid[i][1]][grid[j][1]])
A,C,S,T=hor(U,V),V+neg(U),tr(U)+neg(tr(V)),hor(neg(tr(V)),neg(tr(U)))
I=mat(16,16,unit)
assert mul(A,S)==mul(T,C)==I
assert mul(A,C)==mul(T,S)==mat(16,16,lambda i,j:0)
assert add(mul(C,T),mul(S,A))==mat(32,32,unit)
maxsupport=0
for z in tr(C):
 support=[j for j,x in enumerate(z) if x]
 assert len(support)==7 and {z[j] for j in support} <= {-1,1}
 graph={j:set() for j in support}
 for row in A:
  nz=[j for j in support if row[j]]
  if nz:
   a,b=nz
   assert row[a]*z[a]+row[b]*z[b]==0
   graph[a].add(b);graph[b].add(a)
 connected={support[0]}
 for step in range(7):connected|=set.union(*(graph[j] for j in connected))
 assert connected==set(support)
 for subset in product((0,1),repeat=7):
  for r in A:
   assert abs(sum(t*r[j]*z[j] for t,j in zip(subset,support)))<=1
# Over F2 there are exactly 4 red columns, each supported on its own fiber.
reds={tuple(z%2 for z in c) for c in tr(U)}
assert len(reds)==4 and all(sum(c)==4 for c in reds)
assert all(sum(c[i] for c in reds)==1 for i in range(16))
# Over F3 each blue fiber is spanned by its first 2 columns. Their upper
# 2x2 determinant is 2, hence they are independent; the four fibers are disjoint.
coeff=[(1,0),(0,1),(1,2),(2,2)]
assert (Q[0][0]*Q[1][1]-Q[0][1]*Q[1][0])%3==2
for i,j in grid:
 a,b=coeff[j]
 assert all((r[4*i+j]-a*r[4*i]-b*r[4*i+1])%3==0 for r in V)
overlap=[[r[j] for j in (0,4)] for r in U]
assert sum(bool(a*b) for a,b in overlap)==4
frozen=D.parent/'signed-basis'
res={'submitted_sources':{n:sha256((frozen/n).read_bytes()).hexdigest() for n in ('TENSOR-OBSTRUCTION.md','verify_tensor.py','tensor-check.json')},'matrices_as_in_author_data':P==json.loads((frozen/'tensor-check.json').read_text())['P'] and Q==json.loads((frozen/'tensor-check.json').read_text())['Q'],'split_identities':['AS=I16','TC=I16','AC=0','TS=0','CT+SA=I32'],'connected_signed_circuit_supports':[7]*16,'partial_sums_checked':16*128,'row_coordinates_checked':16*128*16,'red_rank_F2':4,'blue_rank_F3':8,'basis_size':16,'red_indices_with_four_common_rows':[0,4],'rational_basis_minors_enumerated':0}
assert res['matrices_as_in_author_data']
(D/'review.json').write_text(json.dumps(res,indent=2)+'\n')
print('Independent certificate passed.')
