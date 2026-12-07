from fractions import Fraction
from math import gcd, isqrt
import sympy as sp

h,t=sp.symbols('h t')
c=36*h**2+48*h+13
d1,d2=4*h+1,3*(4*h+3)
xs=[0,h,3*h+2,12*h**2+12*h+2]
ds=[1,d1,d2,d1*d2]
ys=[1,(h+1)*(6*h+1),9*(h+1)*(2*h+1),3*(2*h+1)*(12*h**2+14*h+3)]
for x,d,y in zip(xs,ds,ys):
 assert sp.expand((1+x)*(1+4*x)*(1+c*x)-d*y*y)==0
regular=(c-5)/4
assert sp.expand(regular-(9*h*h+12*h+2))==0
assert sp.expand((1+regular)*(1+4*regular)-(1+c*regular))==0

D=1-3*t**2
H=3*t*(1-t)*(3*t-1)
V=-3*t**2+6*t-1
S=1+3*t**2-2*t
assert sp.expand(V**2-D**2-4*H)==0 and sp.expand(3*S**2-3*D**2-4*H)==0
C=(6*H+4*D**2)**2-3*D**4
factor_rows=[sp.factor_list(k) for k in (3*C,4*(C-D**4),C-4*D**4)]
assert [int(k) for k,_ in factor_rows]==[3,48,9]
values=[];columns=[]
for content,fs in factor_rows:
 for f,e in fs:
  assert e==1 and sp.Poly(f,t).is_irreducible
  val=int(f.subs(t,3));values.append(val)
  columns.append({int(p) for p,k in sp.factorint(val).items() if k%2 and p not in (2,3)})
assert values==[2014672,19,28,244,20752]
assert columns==[{11,11447},{19},{7},{61},{1297}]
p=sp.expand(3*C).subs(t,3);q=sp.expand(4*(C-D**4)).subs(t,3)
assert (p//16,q//16)==(377751,389424)
disc_roots=sp.Poly(c*(c-1)*(c-4),h,domain=sp.QQ)
assert disc_roots.degree()==6 and disc_roots.is_sqf
def deg(f):return int(sp.degree(f,h))
def common_roots(f,g):return deg(sp.gcd(f,g))
summary=[]
for i,(x,d) in enumerate(zip(xs,ds)):
 chi=1 if i==0 else 2
 X=sp.expand(4*d*c*(1+x))
 # On c=0 and c=1 the colliding root is zero. On c=4 it is 3dc.
 I2=common_roots(c,X)+common_roots(c-1,X)+common_roots(c-4,X-3*d*c)
 I0=0 if i==0 else deg(d)
 # For the linear twists infinity gives another I0*, with nonzero reduced X.
 if i in (1,2):assert deg(X)==2*chi
 at_infty=max(0,deg(X)-2*chi)//2
 ht=2*chi+2*at_infty-Fraction(I2,2)-I0
 summary.append((chi,I2,I0,at_infty,ht))
assert summary==[(1,2,0,0,1),(2,3,1,0,Fraction(3,2)),(2,3,1,0,Fraction(3,2)),(2,2,2,1,3)]
assert deg(4*c*(1+regular))==4
# X(2P0)=(c+3)^2/4. The target coordinate has poles at c=0.
assert sp.cancel(((4*c)**2-(3*c)*(4*(c-1)))**2/(4*(4*c)*(4*c-3*c)*(4*c-4*(c-1)))-(c+3)**2/4)==0
assert sp.gcd((c-1)*(c-9),c)==1
for p,n in [(5,8),(13,20)]:
 roots=[0,4791,6384];N=1
 for x in range(p):
  rhs=sp.prod(x-r for r in roots)%p
  N+=sum((y*y-rhs)%p==0 for y in range(p))
 assert N==n
v=s=1
for j in range(1,10):
 v,s=2*v+3*s,v+2*s
 assert v*v-3*s*s==-2
 Hn=(v*v-1)//4;Cn=36*Hn**2+48*Hn+13
 marks=[Hn,3*Hn+2,9*Hn**2+12*Hn+2,12*Hn**2+12*Hn+2]
 for x in marks:
  value=(1+x)*(1+4*x)*(1+Cn*x);assert isqrt(value)**2==value
 print(j,Cn,*marks)
print('Verified the four sections, primitive heights and specialization factors.')
