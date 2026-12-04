"""Four-point cube-class construction on Elkies--Rogers Mordell--Weil lattices."""
import sys,re,json,time
from pathlib import Path
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
import numpy as np
import sympy as sy
from slope_grid import add
from four_point_grid import root3

def get_data():
 return {int(D):[(F(x),F(y)) for x,y in values] for D,values in json.loads(Path(__file__).with_name('highrank_points.json').read_text()).items()}
def generators(D,G):
 out=[]
 for x,y in G:
  X=4*x;Y=8*y+(4 if D%2 else 0); assert Y*Y==X**3+16*D*D
  A=(X**3+64*D*D)/X**2;B=Y*(X**3-128*D*D)/X**3
  assert B**2==A**3-432*D**2
  out.append((A,B))
 return out

def group(D,G,radius):
 vals={}
 def generate(j,P,R,coeff):
  if j==len(G):
   if P is None:return
   X,Y=P
   a=(36*D+Y)/(6*X);b=(36*D-Y)/(6*X)
   assert a**3+b**3==D
   v=a**3/D
   if v in vals:raise RuntimeError('unexpected repeated parameter')
   vals[v]=(a,b,tuple(coeff))
   return
  generate(j+1,P,R,coeff+[0])
  x,y=G[j];above=below=P
  for k in range(1,R+1):
   above=add(above,(x,y));below=add(below,(x,-y))
   generate(j+1,above,R-k,coeff+[k]);generate(j+1,below,R-k,coeff+[-k])
 generate(0,None,radius,[])
 return vals

def compare(D,vals,numsig=17,symmetric=True):
 B=sorted(vals);by_size=np.arange(len(B))
 # Chosen primes avoid all denominators, yielding affine reduction for every b.
 tables=[]
 for p0 in sy.primerange(100003,110000):
  p=int(p0)
  if p%3!=1 or any(v.denominator%p==0 for v in B):continue
  res=np.array([(v.numerator%p)*pow(v.denominator%p,-1,p)%p for v in B],dtype=np.int64)
  g=int(sy.primitive_root(p));cosets=np.zeros(p,dtype=np.uint64);seq=np.arange(1,p,dtype=np.int64)
  cubes=np.unique((seq**3)%p)
  for j in range(3):
   cosets[(pow(g,j,p)*cubes)%p]=j
  tables.append((p,res,cosets))
  if len(tables)==numsig:break
 assert len(tables)==numsig
 stats=Counter()
 for i,v in enumerate(B):
  if symmetric and v>F(1,2):continue # b -> 1-b is supplied by negating the Weierstrass point.
  key=np.zeros(len(B),dtype=np.uint64)
  for p,res,cs in tables:
   delta=(res-res[i])%p;tag=cs[delta]
   for j in np.flatnonzero(delta==0):
    if j==i:continue
    d=B[int(j)]-v;n,den=d.numerator,d.denominator
    while not n%p:n//=p
    tag[j]=cs[(n%p)*pow(den%p,-1,p)%p]
   key=key*3+tag
  key[i]=2**64-1
  ix=np.argsort(key);ss=key[ix]
  begins=np.flatnonzero(np.r_[True,ss[1:]!=ss[:-1]])
  counts=np.diff(np.r_[begins,len(B)])
  for beg in begins[counts>=3]:
   end=int(np.searchsorted(ss,ss[beg],side='right'))
   Ix=ix[beg:end]
   for js in combinations(Ix,3):
    U=[B[int(j)] for j in js];qs=[root3((U[0]-v)/(u-v)) for u in U]
    if None in qs:continue
    roots=[qs[j]*f for coordinate in (lambda b:F(1),lambda b:b/v,lambda b:(1-b)/(1-v)) for j,u in enumerate(U) for f in [root3(coordinate(u))]]
    if any(r is None for r in roots):raise AssertionError('inconsistent weighted cube class')
    if len(set(roots))<9:stats['repeated_corners']+=1;continue
    mat=[roots[k:k+3] for k in (0,3,6)]
    assert all(mat[i][j]**3+mat[0][0]**3==mat[i][0]**3+mat[0][j]**3 for i in range(3) for j in range(3))
    stats['signed']+=1
    if min(roots)>0 or max(roots)<0:stats['positive']+=1
    print('GRID',D,'coeffs',[vals[v][2]]+[vals[u][2] for u in U], 'roots',roots,'positive',min(roots)>0 or max(roots)<0,flush=True)
  stats['anchors']+=1
 stats['ordered_differences']=stats['anchors']*(len(B)-1)
 return stats
if __name__=='__main__':
 radius=int(sys.argv[1]);Dsel=list(map(int,sys.argv[2:]))
 data=get_data()
 for D in Dsel or data:
  start=time.monotonic();G=generators(D,data[D]);B=group(D,G,radius)
  print('start',D,'r',len(G),'L1',radius,'vertices',len(B),'max_coord_numbits',max(x.numerator.bit_length() for x in B),'sec',round(time.monotonic()-start,2),flush=True)
  result=compare(D,B)
  print('end',D,dict(result),'sec',round(time.monotonic()-start,2),flush=True)
