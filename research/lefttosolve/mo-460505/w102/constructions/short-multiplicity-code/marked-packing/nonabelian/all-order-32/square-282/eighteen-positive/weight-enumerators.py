"""Integer weight enumerators of a self-orthogonal projective ternary 18-cap code."""
from fractions import Fraction
from math import comb
from itertools import product
def kr(j,w):return sum((-1)**i*2**(j-i)*comb(w,i)*comb(18-w,j-i)for i in range(max(0,j-18+w),min(w,j)+1))
def solve(matrix,target):
 a=[[Fraction(v)for v in row+[b]]for row,b in zip(matrix,target)]
 for i in range(len(a)):
  pivot=next(j for j in range(i,len(a))if a[j][i]);a[i],a[pivot]=a[pivot],a[i]
  a[i]=[v/a[i][i]for v in a[i]]
  for j in range(len(a)):
   if i!=j:a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
 return [r[-1]for r in a]
def make(d):
 m=3**d;w=[6,9,12,15];M=[[kr(j,v)for v in w]for j in range(4)];c0=solve(M,[m*int(j==0)-kr(j,0)for j in range(4)]);u=solve(M,[-kr(j,18)for j in range(4)])
 results=[]
 for t in range(0,m,2):
  c=[x+t*y for x,y in zip(c0,u)]
  if min(c)<0 or any(n.denominator!=1 or int(n)%2 for n in c):continue
  A={0:1,**dict(zip(w,map(int,c))),18:t};B=[]
  for j in range(19):
   v=sum(kr(j,i)*n for i,n in A.items());b,r=divmod(v,m)
   if r or b<A.get(j,0)or(j>0 and b%2):break
   B.append(b)
  if len(B)==19:results.append((t,A[6],A[9],A[12],A[15],B[4]//2,B[5]//2))
 print(d,'A linear forms',list(zip(c0,u)),'cases',len(results),'profiles',results)
if __name__=='__main__':
 for d in range(4,8):make(d)
