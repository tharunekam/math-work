"""Recover all four negative projective points from a rank-three or rank-four covariance."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import sys

def rr(A):
 B=[v[:] for v in A]
 r=0;cols=[]
 for j in range(len(B[0])):
  i=next((h for h in range(r,len(B)) if B[h][j]%3),None)
  if i is None:continue
  B[r],B[i]=B[i],B[r]
  B[r]=[y*B[r][j]%3 for y in B[r]]
  for h in range(len(B)):
   if h!=r:B[h]=[(x-B[h][j]*y)%3 for x,y in zip(B[h],B[r])]
  r+=1;cols.append(j)
 return cols,B
def canon(v):return min(v,tuple(-x%3 for x in v))
def base3(v):return sum(a*3**j for j,a in enumerate(v))
def points(h,d):
 X=[tuple(a//3**i%3 for i in range(d)) for a in h]
 C=[[sum(x[i]*x[j] for x in X)%3 for j in range(d)]for i in range(d)]
 cols,_=rr(C);r=len(cols)
 if r not in (3,4):return
 rows=[tuple(C[i][j] for i in range(d)) for j in cols]
 ix=next(I for I in combinations(range(d),r) if len(rr([[C[i][j] for j in I] for i in I])[0])==r)
 # Coordinates restricted to a nonsingular principal block identify all of col(C).
 C0=[[C[i][j] for j in ix] for i in ix]
 _,R=rr([row+[int(i==j) for j in range(r)]for i,row in enumerate(C0)])
 inverse=[row[r:] for row in R]
 def norm(v,w):return sum(v[ix[i]]*inverse[i][j]*w[ix[j]] for i in range(r) for j in range(r))%3
 pts=set()
 for z in product(range(3),repeat=r):
  if not any(z):continue
  v=canon(tuple(sum(a*b[i] for a,b in zip(z,rows))%3 for i in range(d)))
  pts.add(v)
 if r==3:
  S=[v for v in pts if norm(v,v)==0]
  if len(S)==4:yield S
 else:
  units=sorted(v for v in pts if norm(v,v)==1)
  def basis(selected,later):
   if len(selected)==4:yield selected;return
   for i,b in enumerate(later):yield from basis(selected+[b],[a for a in later[i+1:] if not norm(a,b)])
  yield from basis([],units)
def solve(src,dest):
 counts=Counter()
 with open(dest,'w') as out:
  for raw in open(src):
   graph,word,dim,r,*marks=map(int,raw.split())
   counts['positive']+=1
   X=[tuple(u//3**j%3 for j in range(dim)) for u in marks]
   for sub in points(marks,dim):
    if not all(sum(u[i]*u[j] for u in X)%3==sum(u[i]*u[j] for u in sub)%3 for i in range(dim) for j in range(dim)):
     continue
    counts['decomposed']+=1
    ss=set(canon(x) for x in X+sub)
    if len(ss)!=17 or any(canon(tuple((x[i]+s*y[i])%3 for i in range(dim))) in ss for x,y in combinations(ss,2) for s in (1,2)):continue
    counts['cap']+=1
    print(graph,word,dim,*marks,*[min(base3(v),base3(tuple(-y%3 for y in v))) for v in sub],file=out)
 print(dict(counts))
if __name__=='__main__':solve(*sys.argv[1:])
