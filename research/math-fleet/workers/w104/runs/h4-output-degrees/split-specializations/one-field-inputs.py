from math import gcd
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
def prime_factors(n):
 p=2
 while p*p<=n:
  if n%p==0:
   yield p
   while n%p==0:n//=p
  p+=1
 if n>1:yield n
def primitive(m):
 q=1<<m;N=q-1;ps=list(prime_factors(N))
 return next(f for f in range(q+1,2*q,2) if power(2,N,f)==1 and
             all(power(2,N//p,f)!=1 for p in ps))
for d in (7,11,13):
 o=1
 while pow(2,o,d)!=1:o+=1
 t=d-3;B=2*(1+t*t*(t-2))+3*(d-2)+7
 m=(B*B-1).bit_length()
 while gcd(m,o)!=gcd(2,o):m+=1
 print(d,m,primitive(m))
