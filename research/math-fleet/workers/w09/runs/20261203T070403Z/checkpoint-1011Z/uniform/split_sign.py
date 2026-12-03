from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'combinatorial'))
from stoploss_probe import distributions,product,prod,Counter
from fractions import Fraction
def check(n):
 r=2*n-2;ks=(1,n-1)
 A,_=distributions(n)
 LA=Counter()
 for t,w in A:LA[(t[0],t[-1])]+=w
 v=[tuple(k if i>k else 0 for k in ks) for i in range(2,n+1)]
 v+=[tuple(n-k if i<=k else 0 for k in ks) for i in range(1,n)]
 R=Counter({tuple(r*(n-k) for k in ks):1})
 for d in v:
  C=Counter()
  for t,w in R.items():
   for s in (-1,1):C[tuple(a+s*b for a,b in zip(t,d))]+=w
  R=C
 best=(Fraction(),None)
 # endpoint thresholds multiples of n suffice, concavity along each cell
 for a in range(0,n*r+1,n):
  for b in range(0,n*r+1,n):
   x=Fraction(sum(w*max(u-a,0)*max(v-b,0) for (u,v),w in LA.items()),n**r)
   y=Fraction(sum(w*max(u-a,0)*max(v-b,0) for (u,v),w in R.items()),2**r)
   if x-y<best[0]:best=x-y,(a,b)
 print(n,best,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):check(n)
