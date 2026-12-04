from fractions import Fraction as F
from math import gcd
from sympy import primerange,factorint

def hilbert(A,B):
 ff=lambda x: (factorint(abs(x.numerator)) |factorint(x.denominator))
 for p in {2,*ff(A),*ff(B)}:
  def unit(c):
   a,b=c.numerator,c.denominator;i=0
   while a%p==0:a//=p;i+=1
   while b%p==0:b//=p;i-=1
   P=8 if p==2 else p
   return i,(a*pow(b,-1,P))%P
  m,a=unit(A);n,b=unit(B)
  e=(a-1)*(b-1)//4+m*(b*b-1)//8+n*(a*a-1)//8 if p==2 else (p-1)//2*m*n+m*int(pow(b,(p-1)//2,p)!=1)+n*int(pow(a,(p-1)//2,p)!=1)
  if e%2:return False
 return True
for b in range(2,24):
 for a in range(1,b):
  if gcd(a,b)>1:continue
  t=F(a,b);u=t**3
  if u<=F(1,4):continue
  if hilbert(t,(u-1)/3):print(t,end=' ')
print()
