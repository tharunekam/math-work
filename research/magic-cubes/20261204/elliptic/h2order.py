from math import gcd
from sympy import primerange

def order(p,A,B,C):
 chi=[0]+[-1]*(p-1)
 for a in range(1,p):chi[a*a%p]=1
 nd=chi.index(-1)
 def mul(z,w):return ((z[0]*w[0]+nd*z[1]*w[1])%p,(z[0]*w[1]+z[1]*w[0])%p)
 s1=sum(chi[(A*x**6+B*x**3+C)%p]for x in range(p));s2=0
 for a in range(p):
  for b in range(p):
   z=(a,b);z3=mul(mul(z,z),z);z6=mul(z3,z3);c=(A*z6[0]+B*z3[0]+C)%p;d=(A*z6[1]+B*z3[1])%p;s2+=chi[(c*c-nd*d*d)%p]
 # both leading coefficients square; trace tr1=−s1−1, tr2=−s2−1
 tr1=-1-s1;tr2=-1-s2
 return p*p+1-(p+1)*tr1+(tr1*tr1-tr2)//2

for model in [(25,-17,1),(1,94,49)]:
 g=0
 for p in primerange(11,65):
  if p in [2,3,5,7]:continue
  n=order(p,*model);g=gcd(g,n);print(model,p,n,'gcd',g)
