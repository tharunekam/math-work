"""Check all three representative pairs by polynomial arithmetic, without logarithm tables."""
import csv,math,sys
from pathlib import Path
from functools import cache
def mod(a,f):
 while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
 return a
def gcd2(a,b):
 while b:a,b=b,mod(a,b)
 return a
def mult(a,b,f):
 p=0
 while a:
  t=a&-a;p^=b<<(t.bit_length()-1);a-=t
 return mod(p,f)
def pow2(a,e,f):
 r=1
 while e:
  if e&1:r=mult(r,a,f)
  a=mult(a,a,f);e//=2
 return r
@cache
def field(m,f):
 assert f.bit_length()-1==m and pow2(2,1<<m,f)==2
 for k in range(1,m//2+1):assert gcd2(f,pow2(2,1<<k,f)^2)==1
 return True
@cache
def order(z):
 for i in range(1,z+1):
  if pow(2,i,z)==1:return i
 raise ValueError(z)
def verify(row):
 a,b,C,m,f,y,*xs=map(int,row)
 assert a>b>1 and a%2 and b%2 and a%3 and b%3 and math.gcd(a,b)==1
 assert C==b*math.lcm(order(a),order(b)) and 2%math.gcd(C,m)==0
 assert len(xs)==3 and len({v for x in xs for v in [x,x^1]})==6 and all(x>1 for x in xs)
 assert field(m,f)
 N=(1<<m)-1;inv=pow(b,-1,N)
 for x in xs:
  u=pow2(x,inv,f);v=pow2(x^1,inv,f)
  assert pow2(u,b,f)==x and pow2(v,b,f)==x^1
  assert pow2(u,a,f)^pow2(v,a,f)==y
  assert pow2(u,a-b,f)!=pow2(v,a-b,f)
 return a,b,m
if __name__=='__main__':
 with open(sys.argv[1]) as f:
  rows=csv.reader(f);next(rows);data=[verify(r) for r in rows]
 bound=int(sys.argv[2]);expect={(a,b) for a in range(5,bound+1,2) if a%3 for b in range(5,a,2) if b%3 and math.gcd(a,b)==1}
 seen={(a,b) for a,b,m in data};assert len(seen)==len(data)
 from collections import Counter
 print('expected',len(expect),'verified',len(data),'missing',sorted(expect-seen))
 print('field degrees',dict(sorted(Counter(m for a,b,m in data).items())))
