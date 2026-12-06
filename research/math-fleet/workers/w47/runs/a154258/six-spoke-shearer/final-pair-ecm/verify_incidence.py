"""Independent fast-doubling and sorted-multiplicity replay of ten new prime rows."""
from itertools import groupby
from math import prod
from final_pair_ecm import ROWS,patch_hybrid
import hybrid as h

def fib(n,p):
 if n==0:return 0,1
 a,b=fib(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
 return (d,(c+d)%p) if n%2 else (c,d)
def mx(v):return max(len(list(g)) for k,g in groupby(sorted(v)))
def count(A,B,T,p):
 a=[(s+t)%p for s in A for t in T];b=[(s+t)%p for s in B for t in T];return [mx(a),mx(b),mx(a+b)]
prior={S:{a[0] for a in h.J.get(S,[])} for S,m,old,new,P in ROWS}
patch_hybrid(h)
visits=0;rows=0
for S,m,old,new,P in ROWS:
 D=prod(S)
 for p,mm,whole,part in h.J[S]:
  if p in prior[S]:continue
  assert p in P and mm==m and fib(2*m*D,p)==(0,1) and all(fib(2*m*D//q,p)!=(0,1) for q in [2,*S]+([3] if m==3 else []))
  A=[fib(i,p)[0] for i in range(2,6*D,6)];B=[fib(i,p)[0] for i in range(4,6*D,6)]
  for b in range(6):
   T=[(i,fib(i,p)[0]**2%p) for i in range(b,6*D,6)];assert count(A,B,[v for i,v in T],p)==whole[b];visits+=2*D*D
   for q in S:
    fixed=D//q;g=[[v for i,v in T if i%fixed==j] for j in range(fixed)]
    assert [max(x) for x in zip(*(count(A,B,x,p) for x in g))]==part[str(q)][b];visits+=2*D*D
  rows+=1
assert rows==10 and visits==21789576
print('verified',rows,'rows',visits,'ordered visits')
