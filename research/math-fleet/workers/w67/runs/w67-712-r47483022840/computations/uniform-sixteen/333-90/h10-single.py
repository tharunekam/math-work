from collections import Counter
from itertools import product
from scipy.optimize import linprog
import numpy as np

cases=[([-1,-3,-3],[0]*12+[1],14,5,2,3),([-2,-2,-3],[-1]+[0]*10+[1,1],14,4,4,3),([-2,-2,-2],[-1]*4+[0]*5+[1]*4,15,5,8,4)]
def c2(r):return r*(r-1)//2
def check(case):
 T,W,B,G,w,d=case
 t=10-d
 us=sorted(set(W));columns=set()
 for u in us:
  others=sorted(W);others.remove(u)
  for row in product(range(3),repeat=3):
   r=row.count(1);o=row.count(2);wt=sum(x for x,v in zip(T,row) if v==2)
   for k in range(0 if r>=2 else 1,4-c2(r)):
    for a in range(t+1):
     h=a+k
     for b in range(1,8):
      bw=b-(3-r-o)
      n=9-b-u-o
      if bw<1+a or n<0 or n>12 or 6+u-r<0:continue
      for g in range(max(0,2*h-4),min(7-G,3-u)+1):
       wW=5*b-17-h-c2(u+1)-g-wt
       if not sum(others[:n])<=wW<=(sum(others[-n:]) if n else 0):continue
       columns.add(tuple([int(u==z) for z in us]+[r,o,u*r,k,a,b,g,c2(6+u-r)-c2(r)]))
 rhs=[W.count(u) for u in us]+[27-B-sum(T),18+sum(T),w,d,3*t,60-B,7-G,98+G+d-t]
 A=np.asarray(sorted(columns),dtype=int).T
 res=linprog(np.zeros(len(columns)),A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
 print(case,len(columns),res.message,flush=True)
 if not res.success:
  y=linprog(np.zeros(len(rhs)),A_ub=np.vstack([-A.T,rhs]),b_ub=[0]*len(columns)+[-1],bounds=(None,None),method='highs')
  from fractions import Fraction
  from math import lcm
  a=[Fraction(x).limit_denominator(1000000) for x in y.x];m=lcm(*(x.denominator for x in a));v=[int(x*m) for x in a]
  assert all(sum(a*b for a,b in zip(v,c))>=0 for c in columns) and sum(a*b for a,b in zip(v,rhs))<0
  print('integer separating vector',v,flush=True)
for case in cases:check(case)
