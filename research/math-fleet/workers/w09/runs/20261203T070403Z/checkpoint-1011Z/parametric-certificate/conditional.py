import sys
from pathlib import Path
base=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(base/'uniform'),str(base/'structural')]
from rootconvex import *
from fractions import Fraction
from math import comb
from collections import defaultdict
def matrix(n):
 A=left_measure(n);parts=list(A);ix={p:i for i,p in enumerate(parts)};gen=set()
 for z,p in enumerate(parts):
  for i in range(n):
   for j in range(i+1,n):
    if p[j]==0:continue
    a=list(p);b=list(p);a[i]+=1;a[j]-=1;b[i]-=1;b[j]+=1
    x,y=sorted([ix[tuple(sorted(a,reverse=True))],ix[tuple(sorted(b,reverse=True))]])
    gen.add((z,x,y))
 gen=sorted(gen)
 rows=[];cols=[];data=[]
 for j,(z,x,y) in enumerate(gen):
  rows.extend([j,j,j]);cols.extend([z,x,y]);data.extend([2,-1,-1])
 return A,parts,gen,coo_matrix((data,(rows,cols)),shape=(len(gen),len(parts))).tocsc()
def conditional(n,s):
 q,t=divmod(2*(n-1-s),n); B=defaultdict(Fraction)
 for h in range(max(0,s+t-n),min(s,t)+1):
  p=(q+3,)*h+(q+2,)*(s-h)+(q+1,)*(t-h)+(q,)*(n-s-t+h)
  B[p]+=Fraction(comb(s,h)*comb(n-s,t-h),comb(n,t))
 return B
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  A,parts,gen,M=matrix(n)
  for s in range(n):
   B=conditional(n,s)
   c=[float(A[p]-B.get(p,0)) for p in parts]
   v=linprog(c,A_ub=M,b_ub=np.zeros(len(gen)),bounds=(-1,1),method='highs')
   print(n,s,round(v.fun,7),flush=True)
