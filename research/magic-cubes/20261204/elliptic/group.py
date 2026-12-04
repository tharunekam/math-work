from fractions import Fraction as F
from itertools import combinations
import sys,math,time

def neg(P):return None if P is None else (P[0],-P[1])
def plus(P,Q):
 if P is None:return Q
 if Q is None:return P
 x,y=P;u,v=Q
 if x==u:
  if y==-v:return None
  k=3*x*x/(2*y)
 else:k=(y-v)/(x-u)
 r=k*k-x-u
 return r,k*(x-r)-y

def fromroots(x,y,k):
 return 12*k/(y-x),36*k*(y+x)/(y-x)
def toroots(P,k):
 if P is None or not P[0]:return None
 x,y=P;return (y-36*k)/(6*x),(y+36*k)/(6*x)

def generate(roots,k,D):
 pts=[fromroots(a,b,k) for a,b in roots];O=None
 def walk(C,i,d):
  if i==len(pts):
   yield C;return
  yield from walk(C,i+1,d)
  p=None
  for j in range(1,d+1):
   p=plus(p,pts[i]);yield from walk(plus(C,p),i+1,d-j);yield from walk(plus(C,neg(p)),i+1,d-j)
 seen=set()
 for pt in walk(None,0,D):
  if pt in seen:continue
  seen.add(pt);z=toroots(pt,k)
  if z and z[0]>0 and z[1]>0:yield z

if __name__=='__main__':
 fn=sys.argv[1];D=int(sys.argv[2]);count=cases=0
 for line in open(fn):
  k,n,*items=map(int,line.split());roots=[(F(items[i],items[i+2]),F(items[i+1],items[i+2])) for i in range(0,len(items),3)]
  new=list(generate(roots,k,D)); print(k,n,len(new),*(v for i in range(0,len(items),3) for v in (items[i],items[i+1],items[i+2])),*(v for a,b in new for v in (a.numerator,a.denominator)),flush=False);count+=len(new);cases+=(len(new)-2)*(n*(n-1)//2)
 print('Generated',count,'positive pairs,',cases,'base 2x3s',file=sys.stderr)
