from fractions import Fraction as Q
from collections import Counter
from group import plus,neg
from sympy import Symbol,Poly,QQ,integer_nthroot
import sys

def mult(n,P):
 if n<0:return mult(-n,neg(P))
 if not n:return None
 R=mult(n//2,P);S=plus(R,R);return plus(S,P) if n&1 else S

def root(v,n):
 if v<0 and n%2==0:return None
 a,i=integer_nthroot(abs(v.numerator),n);b,j=integer_nthroot(v.denominator,n)
 return (1 if v>=0 else -1)*Q(a,b) if i and j else None

x=Symbol('x');basis={};counts=Counter()
for row in open(sys.argv[1]):
 items=row.split();z,a,b,sc,r=map(Q,items[:5]);k=int(items[5]);gen=[(Q(items[6+2*i]),Q(items[7+2*i])+a/2)for i in range(k)];basis[z]=a,b,sc,r,gen
for row in open(sys.argv[2]):
 items=row.split();z=Q(items[0]);a3,b0,sc,r,gen=basis[z];P=None
 for n,q in zip(items[1:],gen):P=plus(P,mult(int(n),q))
 assert P;X=sc*sc*P[0]+r
 a=-17*z**3+3*z*z-3*z+1;b=-129*z**3-9*z*z-27*z-3;c=-69*z**3+9*z*z+9*z+3;d=-z**3-3*z*z+21*z-1
 f=a*x**3+b*x*x+c*x+d;h=(b*b-3*a*c)*x*x+(b*c-9*a*d)*x+c*c-3*b*d
 us=Poly(X**3*f**2-64*h**3,x,domain=QQ).ground_roots();lifts=[]
 for uu in us:
  u=Q(uu);v=root(Q(f.subs(x,uu)),3);t=root(u,3);y=root(u*z*z+(u-1)/3,2)
  if t is None or y is None or v is None:continue
  lifts.append((u,t,y,v));
  if t<=0 or u<=Q(1,4) or u>=1:counts['outside canonical range']+=1;continue
  x0=t*z;U=-(1+2*u)/(1-u);V=3*t/(1-u);H=-3*t*t/(1-u);J=(2+u)/(1-u)
  for yy in {y,-y}:
   R=[t-x0,1-yy,U*x0-V*yy,1+yy,t+x0,H*x0-J*yy,U*x0+V*yy,H*x0+J*yy,t*v/(1-u)]
   assert all(R[3*i+j]**3==R[3*i]**3+R[j]**3-R[0]**3 for i in range(3) for j in range(3))
   if min(R)>0 and len(set(R))==9:print('WITNESS',R);counts['witness']+=1
   else:counts['nonpositive or repeated']+=1
 print(z,'coeff',items[1:],'rational u roots',len(us),'all simultaneous lifts',lifts)
print('counts',counts)
