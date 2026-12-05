"""Certify one F4-defined three-pair component for each bounded positive rational core."""
import argparse,csv,sys
from math import gcd,lcm
from pathlib import Path
from functools import cache
ROOT=Path(__file__).resolve().parent
def rem(x,f):
 while x.bit_length()>=f.bit_length():x^=f<<(x.bit_length()-f.bit_length())
 return x
def times(x,y,f):
 z=0
 while y:
  if y&1:z^=x
  x=rem(x<<1,f);y>>=1
 return z
def power(x,e,f):
 z=1
 while e:
  if e&1:z=times(z,x,f)
  x=times(x,x,f);e>>=1
 return z
def primes(n):
 p=2
 while p*p<=n:
  if n%p==0:
   yield p
   while n%p==0:n//=p
  p+=1
 if n>1:yield n
@cache
def order(a):
 if a==1:return 1
 t=1;v=2%a
 while v!=1:t+=1;v=2*v%a
 return t
@cache
def field(m):
 q=1<<m;N=q-1;fs=list(primes(N));poly=next(f for f in range(q+1,2*q,2)
       if power(2,N,f)==1 and all(power(2,N//p,f)!=1 for p in fs))
 exp=[0]*N;log=[0]*q;x=1
 for i in range(N):
  assert not(i and x==1)
  exp[i]=x;log[x]=i;x=rem(x<<1,poly)
 assert x==1
 pairs=[(v,log[v],log[v^1],(log[v]-log[v^1])%N) for v in range(2,q,2)]
 return poly,exp,pairs
@cache
def witness(m,expo,critical):
 # critical = gcd(a-b,N).  A nonzero input representative x is simple exactly
 # when the order of x/(x+1) fails to divide critical.
 N=(1<<m)-1;p,exp,pairs=field(m);rows={}
 for x,u,v,ratio in pairs:
  if ratio*critical%N==0:continue
  y=exp[expo*u%N]^exp[expo*v%N]
  xs=rows.setdefault(y,[]);xs.append(x)
  if len(xs)==3:return [m,p,y,*xs]
 return None
def search(a,b,maxm):
 C=b*lcm(order(a),order(b))
 for m in range(3,maxm+1):
  if 2%gcd(m,C):continue
  N=(1<<m)-1
  if gcd(b,N)!=1:continue
  d=a*pow(b,-1,N)%N;w=witness(m,d,gcd(a-b,N))
  if w:return [a,b,C,*w]
 return None
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--maximum',type=int,default=255);p.add_argument('--degree',type=int,default=16);a=p.parse_args()
 out=ROOT/f'rational-witnesses-{a.maximum}.csv';missing=[]
 with out.open('w',newline='') as f:
  w=csv.writer(f,lineterminator='\n');w.writerow('a b constant_multiple field_degree binary_modulus output x1 x2 x3'.split())
  for x in range(5,a.maximum+1,2):
   if x%3==0:continue
   for y in range(5,x,2):
    if y%3==0 or gcd(x,y)>1:continue
    r=search(x,y,a.degree)
    if r:w.writerow(r)
    else:missing.append([x,y])
 print('missing:',missing)
