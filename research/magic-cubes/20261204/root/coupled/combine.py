"""Exact simultaneous count without enumerating a 26-dimensional coefficient box."""
from pathlib import Path
import json
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from math import prod
p=Path(__file__).resolve().parent
def chars(axis,m):
 tb=axis['addition_table'];n=len(tb);coords={0:()};r=0
 assert tb[0]==list(range(n))
 for z in range(n):
  if z in coords:continue
  nc={}
  for j,c in coords.items():
   w=j
   for h in range(m):
    assert w not in nc;nc[w]=(*c,h);w=tb[w][z]
   assert w==j
  coords=nc;r+=1
 assert len(coords)==n==m**r
 assert all(coords[tb[i][j]]==tuple((a+b)%m for a,b in zip(coords[i],coords[j])) for i in range(n) for j in range(n))
 return coords,[[coords[j][k] for j in axis['generator_labels']] for k in range(r)]
def constraints(o):
 m=o['m'];rows=[];cs=[]
 for i,axis in enumerate(o['axes']):
  cmap,mm=chars(axis,m);cs.append(cmap)
  for v in mm:rows.append([0]*sum((7,9,10)[:i])+v+[0]*sum((7,9,10)[i+1:]))
 bad=[sum((list(cs[i][j]) for i,j in enumerate(t)),[]) for t in o['forbidden']]
 assert len(bad)==len(set(map(tuple,bad))) and all(len(y)==len(rows) for y in bad)
 return rows,bad
def kernel(rows,q):
 n=len(rows);A=[a.copy()+[int(i==j) for j in range(n)] for i,a in enumerate(rows)];r=0
 for j in range(26):
  h=next((i for i in range(r,n) if A[i][j]),None)
  if h is None:continue
  A[r],A[h]=A[h],A[r];u=pow(A[r][j],-1,q);A[r]=[x*u%q for x in A[r]]
  for i in range(n):
   if i!=r and A[i][j]:
    s=A[i][j];A[i]=[(a-s*b)%q for a,b in zip(A[i],A[r])]
  r+=1
 K=[w[26:] for w in A[r:]]
 assert all(all(sum(v[i]*rows[i][j] for i in range(n))%q==0 for j in range(26)) for v in K)
 return r,K
def comb(o,m,fn=constraints):
 rows=[];ys=[];starts=[]
 for a in o:
  v,b=fn(a);starts.append(len(rows));rows+=v;ys.append(b)
 r,K=kernel(rows,m);nd=len(K);zero=(0,)*nd;dist=Counter({zero:1})
 if not K:return prod(len(y) for y in ys),r,0
 for start,bs in zip(starts,ys):
  q=Counter(tuple(sum(x*k[start+j] for j,x in enumerate(y))%m for k in K) for y in bs)
  new=Counter()
  for v,n in dist.items():
   for w,b in q.items():new[tuple((x+y)%m for x,y in zip(v,w))]+=n*b
  dist=new
 return dist[zero],r,nd
if __name__=='__main__':
 j=json.loads((p/'triad_image.json').read_text());res={}
 for m in j['moduli']:
  A=[r for r in j['obstructions'] if r['m']==m];density=F(1);details=[]
  for k in range(1,len(A)+1):
   for S in combinations(A,k):
    count,r,n=comb(S,m);f=F(count,m**r);density+=(-1)**k*f
    details.append(dict(primes=[s['p'] for s in S],image_rank=r,dependencies=n,simultaneous_forbidden_images=count,contribution=str(f)))
  assert 0<=density<=1;res[m]=dict(survival=str(density),coefficients_surviving=int(density*m**26),subsets=details)
 total=prod(F(v['survival']) for v in res.values());assert total<=F(j['crt_upper_density'])
 (p/'combined_counts.json').write_text(json.dumps(dict(moduli=res,crt_modulus=prod(map(int,res)),total_density=str(total),allowed=int(total*210**26),total=210**26),indent=2)+'\n')
 print([(q,v['survival']) for q,v in res.items()]);print('exact joint fraction',total,'percentage',100*float(total))
