"""Independent exact exclusion for the five odd, small-relation rank-two planes.

No bounded interval sweep, trial model, numerical linear algebra, or primary solver
is used. Every specialization is excluded by an explicit additional short row,
by parity, or by a verified dissociated six-set.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json, random

planes=[(0,0,0,0,0,0,0,1,-5,-3),(0,0,1,-3,0,-2,6,-1,3,-2),
 (0,0,1,-3,0,-1,3,-1,3,-5),(0,1,-4,-1,-1,4,1,-2,0,-2),
 (0,1,-2,-1,-1,2,1,-3,-3,3)]

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def prim(a):
 g=gcd(*a)
 if not g:return tuple(a)
 if next(x for x in a if x)<0:g=-g
 return tuple(x//g for x in a)
def cross(a,b):return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]
def orient(v):return v if next((x for x in v if x),0)>=0 else tuple(-x for x in v)
def subs(items):
 s={0}
 for x in items:s|={a+x for a in s}
 return s

def verify_case(no,w):
 count=Counter();q=[[0]*5 for _ in range(5)]; piv=[]
 for (i,j),x in zip(combinations(range(5),2),w):
  q[i][j]=x;q[j][i]=-x
  if x%2:piv.append((i,j))
 # Alternating Pluecker coordinates give a decomposable rational rank-two row space.
 for i,j,k,l in combinations(range(5),4):assert q[i][j]*q[k][l]-q[i][k]*q[j][l]+q[i][l]*q[j][k]==0
 a,b=piv[-1];free=[i for i in range(5) if i!=a and i!=b]
 cols=[]
 for i in range(5):
  if i==a:cols.append(tuple(-q[j][b] for j in free))
  elif i==b:cols.append(tuple(-q[a][j] for j in free))
  else:cols.append(tuple(q[a][b] if j==i else 0 for j in free))
 assert all(sum(v)%2 for v in cols)
 assert all(all(sum(q[k][i]*v[j] for i,v in enumerate(cols))==0 for j in range(3)) for k in range(5))
 # Use balanced base to encode vectors with an exact inverse. All subset sums
 # appearing in the graph and ternary rows of all six points fit without a carry.
 M=max(sum(abs(c[j]) for c in cols) for j in range(3));K=2*(6*M+1)+1
 def enc(v):return v[0]+K*(v[1]+K*v[2])
 def dec(z):
  digs=[]
  for _ in range(3):
   z,t=divmod(z+K//2,K);digs.append(t-K//2)
  assert z==0
  return tuple(digs)
 basis=tuple(enc(orient(v)) for v in cols)
 assert len(subs(basis))==32
 forbidden=set()
 for c in product(range(-3,4),repeat=5):
  v=tuple(sum(c[i]*cols[i][j] for i in range(5)) for j in range(3))
  if any(v):forbidden.add(prim(v))
 xset=set()
 for c in product((-1,0,1),repeat=5):
  if sum(c)%2:
   v=tuple(sum(c[i]*cols[i][j] for i in range(5)) for j in range(3))
   p=enc(orient(v))
   if p!=0 and p not in basis:xset.add(p)
 xv=sorted(xset);n=len(xv);adj=[0]*n
 # A pair is legal only if every four basis elements combined with that
 # pair are symbolically dependent. All rows involved have supnorm <= 3.
 four=[subs(t) for t in combinations(basis,4)]
 for u,v in combinations(range(n),2):
  xu,xv_=xv[u],xv[v]
  if any(len(s|{y+xu for y in s}|{y+xv_ for y in s}|{y+xu+xv_ for y in s})==64 for s in four):continue
  adj[u]|=1<<v;adj[v]|=1<<u
 cliques=set()
 def maximal(R,P,X):
  if len(R)+P.bit_count()<13:return
  if not P:
   if not X:cliques.update(combinations(sorted(R),13))
   return
  pivot=max((j for j in range(n) if ((P|X)>>j)&1),key=lambda j:(adj[j]&P).bit_count())
  children=P&~adj[pivot]
  while children:
   bit=children&-children;children-=bit; j=bit.bit_length()-1
   maximal(R+(j,),P&adj[j],X&adj[j]);P-=bit;X|=bit
 maximal((),(1<<n)-1,0)
 count['cliques']=len(cliques)
 rng=random.Random(9141)
 @cache
 def normals(t):
  # An identically dependent six-set gives no splitting information.
  if len(subs(t))<64:return None
  even={0};odd=set()
  for x in t:even,odd=even|{z+x for z in odd}|{z-x for z in odd},odd|{z+x for z in even}|{z-x for z in even}
  normals={prim(dec(x)) for x in even if x}
  return tuple(sorted(h for h in normals if not sum(h)%2 and h not in forbidden))
 @cache
 def extra_short(p):
  if 0 in p or any(t%2==0 for t in p):return 'not_all_odd'
  for v in forbidden:
   if dot(v,p)==0:return 'extra_short'
  return ''
 def actual_independent(points,p):
  vals=[abs(dot(dec(v),p)) for v in points]
  if 0 in vals or len(set(vals))<len(vals):return True
  return any(len(subs(s))==64 for s in combinations(vals,6))
 for cli in sorted(cliques):
  val=basis+tuple(xv[i] for i in cli)
  # Order is a search heuristic. A selected sextuple exhausts all its
  # sufficient cutting normals, so the checker can stop as soon as one works.
  poss=[t for t in combinations(val,6) if sum(x in basis for x in t)<=3]
  rng.shuffle(poss)
  best=None
  for t in poss[:60]:
   hs=normals(t)
   if hs is not None and (best is None or len(hs)<len(best)):best=hs
   if best==():break
  if best is None:
   best=next((hs for t in poss if (hs:=normals(t)) is not None),None)
  assert best is not None
  if not best:count['generic_direct']+=1;continue
  for h in best:
   count['section']+=1
   for t in poss:
    hs=normals(t)
    if hs is None or h in hs:continue
    # The chosen sextuple is independent throughout h-perp outside lines
    # obtained by imposing a distinct primitive collision normal g.
    points={prim(cross(h,g)) for g in hs}
    for p in points:
     why=extra_short(p)
     if why:count[why]+=1
     else:
      assert actual_independent(val,p), (no,cli,h,t,p,'counterexample')
      count['point_checked']+=1
    break
   else:raise AssertionError((no,cli,h,'no branch'))
 return dict(case=no,wedge=w,outcome='PASS',counts=count)

if __name__=='__main__':
 for i,plane in enumerate(planes):print(json.dumps(verify_case(i,plane)),flush=True)
