"""Replace a whole row or column of an eight-cube near-square; never merely fill its forced hole."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product as cart
from sympy import primerange
from sympy.external.gmpy import iroot
from math import gcd
from functools import reduce,lru_cache
from collections import Counter
import json,sys
from product import neg,add,exact_at,cube_root
from verify_cube_witness import verify
here=Path(__file__).resolve().parent
def prepare(line):
 raw=[0 if x=='?' else int(x) for x in line.split()[1:]]
 assert len(raw)==9 and len(set(raw))==9 and reduce(gcd,raw)==1
 h=raw.index(0);val=[x**3 for x in raw]
 target=sum(val[0:3]);assert h//3!=0
 val[h]=target-sum(val[3*(h//3):3*(h//3)+3])
 assert val[h]>0 and not iroot(val[h],3)[1] and len(set(val))==9
 assert all(sum(val[k::3])==target==sum(val[k*3:k*3+3]) for k in range(3))
 idx=(0,7,5,8,3,1,4,2,6);grid=[[raw[idx[3*i+j]] for j in range(3)] for i in range(3)]
 A=[[val[idx[3*i+j]] for j in range(3)] for i in range(3)]
 assert all(A[i][j]-A[i][0]==A[0][j]-A[0][0] for i in range(3) for j in range(3))
 return grid,A
def reduce_pt(P,p):
 x,y=P
 if x.denominator%p==0:
  assert y.denominator%p==0;return None
 assert y.denominator%p
 return tuple(v.numerator*pow(v.denominator,-1,p)%p for v in P)
def solve(M,A,B):
 h,j=next((i,j) for i in range(3) for j in range(3) if not M[i][j])
 r,s=sorted([i for i in range(3) if i!=h],key=lambda i:A[i][0])
 K=A[s][0]-A[r][0];delta=A[h][0]-A[r][0];assert K>0
 G=[]
 for k in range(3):
  u,v=F(M[s][k]),-F(M[r][k]);assert u**3+v**3==K
  x=12*K/(u+v);y=36*K*(u-v)/(u+v)
  assert y*y==x**3-432*K*K;G.append((x,y))
 vectors=list(cart(range(-B,B+1),repeat=3));primes=[];counts=[];controls=0
 for p0 in primerange(7,750):
  p=int(p0)
  if p%3!=1 or K%p==0:continue
  gs=[reduce_pt(P,p) for P in G]
  multip=[]
  for g in gs:
   pos=[None]
   for z in range(B):pos.append(add(pos[-1],g,p))
   multip.append([neg(pt,p) for pt in pos[:0:-1]]+pos)
  cubes={z**3%p for z in range(p)}
  def test(pt):
   if pt is None or pt[0]==0:return True
   x,y=pt;v=(y-36*K)*pow(6*x,-1,p)%p
   return (v**3+delta)%p in cubes
  for k in range(3):
   if k!=j:assert test(gs[k]);controls+=1
  ab={}
  def ok(v):
   a,b,c=v
   if (a,b) not in ab:ab[a,b]=add(multip[0][a+B],multip[1][b+B],p)
   return test(add(ab[a,b],multip[2][c+B],p))
  vectors=[v for v in vectors if ok(v)];primes.append(p);counts.append(len(vectors))
  if len(primes)>=32:break
 # Exact rational checks on every surviving coefficient vector.
 cats=Counter();wins=[];coords=set()
 for v in vectors:
  pt=exact_at(G,v)
  if pt in coords:cats['duplicate_point']+=1;continue
  coords.add(pt)
  if pt is None or pt[0]==0:cats['pole']+=1;continue
  x,y=pt;lo=(y-36*K)/(6*x);hi=(y+36*K)/(6*x)
  assert hi**3-lo**3==K
  if not (lo>0 and hi>0):cats['nonpositive']+=1;continue
  w=cube_root(lo**3+delta)
  if w is None:cats['forced_not_positive_cube']+=1;continue
  out=[list(t) for t in M];out[r][j]=lo;out[s][j]=hi;out[h][j]=w
  if len({a for rr in out for a in rr})<9:cats['repetition']+=1;continue
  wins.append(verify({'kind':'additive_roots','roots':[[str(t) for t in rr] for rr in out]}));cats['full']+=1
 assert sum(cats.values())==len(vectors)
 return dict(K=str(K),delta=str(delta),primes=primes,counts=counts,controls=controls,exact=dict(cats),wins=wins)
if __name__=='__main__':
 B=int(sys.argv[1]);lines=[l for l in (here/'sum_atlas60000.log').read_text().splitlines() if l.startswith('eight ')]
 out=[]
 for n,l in enumerate(lines):
  M,A=prepare(l)
  for t in [0,1]:
   x=solve(M if not t else list(zip(*M)),A if not t else list(zip(*A)),B)
   out.append(dict(seed=n,transpose=t,**x))
   if x['wins']:print('FULL',n,t,x['wins'],flush=True)
  if n%24==0:print('seed',n,flush=True)
 path=here/('near_axis'+str(B)+'.json')
 path.write_text(json.dumps(dict(B=B,near_rows=len(lines),runs=out,total_vectors=len(out)*(2*B+1)**3,wins=sum(len(r['wins']) for r in out)),separators=(',',':'))+'\n')
 print('done',len(out),len(out)*(2*B+1)**3)
