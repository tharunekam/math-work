"""Replay an entire saved H1 endpoint search tree with only Python's stdlib.

Closes a region if every selected half-mass endpoint is feasible and the
nonnegative weighted average of their energy margins is certified. A full
subtree transfer uses both signs of every split. Outputs separate counts of
verified leaves, unfinished leaves and true whole-cell coverage.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,json,hashlib
root=Path(__file__).resolve().parent
edges={(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)}
def adj(i,j):return (min(i,j),max(i,j)) in edges
def bit(mask,i):return mask>>i&1
def indicator(a):return [int(x in a) for x in range(13)]
def getbase(c):
 R=[[int(j==i) for j in range(13)] for i in range(13)]
 indep={m for m in range(8192) if not any(bit(m,i)*bit(m,j) for i,j in edges)}
 R.extend([2-5*bit(m,j) for j in range(13)] for m in sorted(indep) if all(m|1<<i not in indep for i in range(13) if not bit(m,i)))
 R.extend([int(j==a)-int(j==b) for j in range(13)] for a,b in [(5,6),(5,8),(8,9)])
 R.append([-1]*5+[1]*8);extra=[]
 for (a,b),code in zip([x for x in combinations(range(5),2) if x not in edges],format(c,'05b')):
  core=indicator([a,b]);h=[50*x-11 for x in core]
  if code=='1':
   avail={a,b}|{j for j in range(5,13) if not adj(a,j) and not adj(b,j)}
   R.append([1-2*x for x in indicator(avail)]);extra.append(h)
  else:R.append([-x for x in h])
 return R+extra
M=[(i,j) for i in range(13) for j in range(i,13)]
one=[1 if i==j else 2 for i,j in M]
density=[(50 if (i,j) in edges else 0)-4*s for (i,j),s in zip(M,one)]
def mult(a,b):return [a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in M]
@lru_cache(None)
def margin(mask,j):
 assert not bit(mask,j)
 mat=[[F(2*int(a==b)*bit(mask,a)+(1-2*bit(mask,b) if a==j else 0),2) for b in range(13)] for a in range(13)]
 assert all(sum(row[i] for row in mat)==F(1,2) for i in range(13))
 # Only the selected vertices matter. Expand both orientations from scratch.
 active={a for a in range(13) if bit(mask,a) or a==j}
 energy=[F(0)]*91
 for a,b in edges:
  if not (a in active and b in active):continue
  q=mult(mat[a],mat[b]);energy=[x+2*y for x,y in zip(energy,q)]
 return [s-25*x for s,x in zip(one,energy)]
def dual(C,terms,target):
 assert all(0<=i<len(C) and F(q)>=0 for i,q in terms)
 assert all(sum(F(q)*C[i][k] for i,q in terms)==x for k,x in enumerate(target))
def check(file):
 raw=file.read_bytes();tree=json.loads(raw);c=tree['cell'];C=getbase(c);assert tree['base']==C
 nodes=tree['nodes'];pending=set(tree['pending']);visited=set();hits=[];open_paths=[];npol=0
 def walk(path,C):
  nonlocal npol
  if path not in nodes:assert path in pending;open_paths.append(path);return
  visited.add(path);n=nodes[path];kind=n.get('kind')
  if kind=='split':
   m=n['mask'];assert 0<m<8191;row=[2*bit(m,k)-1 for k in range(13)]
   walk(path+'0',C+[[-x for x in row]]);walk(path+'1',C+[row]);return
  if kind=='empty':dual(C,n['dual'],[-1]*13);hits.append(path);return
  if kind!='endpoint_mixture':open_paths.append(path);return
  lhs=[F(0)]*91;rhs=[F(0)]*91;total=F(0)
  for mask,j,q,lo,hi in n['policies']:
   q=F(q);assert q>0 and 0<=mask<8192 and 0<=j<13 and not bit(mask,j);npol+=1;total+=q
   dual(C,lo,[1-2*bit(mask,k) for k in range(13)])
   dual(C,hi,[2*bit(mask|1<<j,k)-1 for k in range(13)])
   lhs=[a+q*b for a,b in zip(lhs,margin(mask,j))]
  assert total==1
  for term in n['terms']:
   q=F(term[-1]);assert q>=0
   if term[0]=='density':poly=density
   else:
    i,j,_=term;assert 0<=i<=j<len(C);poly=mult(C[i],C[j])
   rhs=[a+q*b for a,b in zip(rhs,poly)]
  assert lhs==rhs;hits.append(path)
 walk('',C);assert visited==set(nodes);assert pending<=set(open_paths)
 return {'cell':c,'packet_sha256':hashlib.sha256(raw).hexdigest(),'closed_leaves':len(hits),'closed_paths':hits,'open_leaves':len(open_paths),'whole_cell':not open_paths,'exact_endpoint_policies':npol,'coefficient_equalities':91*len([n for n in nodes.values() if n.get('kind')=='endpoint_mixture'])}
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('packets',type=Path,nargs='+');args=ap.parse_args();print(json.dumps([check(p) for p in args.packets],indent=2))
