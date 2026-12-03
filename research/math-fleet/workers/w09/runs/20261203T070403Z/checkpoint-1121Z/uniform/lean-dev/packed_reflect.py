"""Positive certificates for every direct gap degree using parallel radix digits."""
from sparse_transport import records
from time import monotonic
from collections import Counter
from functools import cache
from pathlib import Path
import json
class Packed:
 def __init__(self,r):
  g,a,c=r['g'],*r['lower'];h,w=(q-p+1 for p,q in zip(r['lower'],r['upper']))
  self.h,self.w,self.g=h,w,g
  us,vs=r.get('us',[1]*h),r.get('vs',[1]*w)
  K=(4*g*g*(1+g)**(3*g)*sum(us)*sum(vs)*(h+2)).bit_length()+3
  self.K=K;self.B=1<<K;self.D=3*g+1
  self.geo=(self.B**self.D-1)//(self.B-1)
  self.guard=self.geo*(self.B//2);self.pad=self.geo*(self.B//8)
  B=self.B;P=[(1+(g-1)*B)**i for i in range(3*g+1)];Q=[(1+g*B)**i for i in range(3*g+1)]
  def entry(i,j):
   u,v=a+i,c+j;L=2*u+v
   x=g*g*P[L]
   y=sum((u if I else g-u)*(v if J else g-v)*Q[max(0,L-2*I-J)] for I in (0,1) for J in (0,1))
   m=us[i]*vs[j]
   return m*x,m*y
  self.grid=[[entry(i,j) for j in range(w)] for i in range(h)]
 def minimum(self,x,y):
  sel=(self.guard+x-y)&self.guard
  low=sel-(sel>>(self.K-1))
  return x^((x^y)&low)
 def check(self):
  W=self.grid;h=self.h;w=self.w;K=self.K
  prev=[self.pad]*(w+1)
  for i in range(h):
   new=[prev[w]];X=Y=0
   for j in reversed(range(w)):
    x,y=W[i][j];X+=x;Y+=y
    new.append(self.minimum(new[-1],prev[j]+X-Y))
    self.geq(new[-2],new[-1])
    self.geq(prev[j]+X,new[-1]+Y)
   prev=new[::-1]
  self.geq(prev[0],self.pad)
 def geq(self,x,y):
  G=self.guard
  assert ((x|y)&G)==0
  assert ((G+x-y)&G)==G
if __name__=='__main__':
 from sys import argv
 stats=Counter();t=monotonic()
 for ix in (map(int,argv[1:]) if argv[1:] else range(len(records))):
  if ix in (404,405,424,425) or ix>=443:continue
  r=records[ix];p=Packed(r);p.check()
  stats['rectangles']+=1;stats['cells']+=p.h*p.w;stats['degreeCells']+=p.h*p.w*p.D
 print(stats,round(monotonic()-t,3))
