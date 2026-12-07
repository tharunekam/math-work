from sympy.polys.fields import field
from sympy import QQ
from math import isqrt
from itertools import product
K,t=field('t',QQ)
one=K.one
D=1-3*t*t
H=3*t*(1-t)*(3*t-1)
h=H/D**2
v=(-3*t*t+6*t-1)/D
s=(1+3*t*t-2*t)/D
c=36*h*h+48*h+13
F=(6*H+4*D**2)**2-3*D**4
p=3*F;q=4*(F-D**4)
xs=[0,h,3*h+2,12*h*h+12*h+2]
ys=[1,(h+1)*(6*h+1)*v,27*(h+1)*(2*h+1)*s,9*v*s*(2*h+1)*(12*h*h+14*h+3)]
G=[(4*F*(1+x),4*F*D**2*y) for x,y in zip(xs,ys)]
def add(P,Q):
 if P is None:return Q
 if Q is None:return P
 X,Y=P;U,V=Q
 if X==U:
  if Y==-V:return None
  k=(3*X*X-2*(p+q)*X+p*q)/(2*Y)
 else:k=(Y-V)/(X-U)
 xx=k*k+p+q-X-U
 return (xx,k*(X-xx)-Y)
def neg(P):return (P[0],-P[1]) if P else None
def mul(n,P):
 if n<0:return mul(-n,neg(P))
 Q=None
 while n:
  if n%2:Q=add(Q,P)
  n//=2
  if n:P=add(P,P)
 return Q
def polyroot(P):
 cc,ff=P.factor_list();a,b=int(cc.numerator),int(cc.denominator)
 assert a>=0 and isqrt(a)**2==a and isqrt(b)**2==b,(a,b)
 U=P.ring.ground_new(QQ(isqrt(a),isqrt(b)))
 for l,e in ff:
  assert e%2==0
  U*=l**(e//2)
 return U
def sqrt(f):
 return K.new(polyroot(f.numer),polyroot(f.denom))
A=None
for P in G:A=add(A,P)
assert (A[0].numer.degree(),A[0].denom.degree())==(28,20)
# Either coherent set of signs gives a half; the other choices differ by a branch point.
x,y=A;r=[sqrt(x-e) for e in (0,p,q)]
if r[0]*r[1]*r[2]!=-y:r[0]=-r[0]
b=r[0]*r[1]+r[0]*r[2]+r[1]*r[2];R=(x+b,-y-sum(r)*b)
assert add(R,R)==A
assert (R[0].numer.degree(),R[0].denom.degree())==(18,10)
def regular(X):
 # The two zeros of D are the two deleted points. The parameter t=infinity is affine.
 X=K(X)
 nn,dd=X.numer,X.denom
 if nn.degree()>dd.degree():return False
 while dd.degree()>0:
  u,rem=divmod(dd,D.numer)
  if rem:return False
  dd=u
 return True
def translated_x(P,j):
 if P is None:return None if j<0 else (0,p,q)[j]
 xx=P[0]
 if j<0:return xx
 roots=(0,p,q);e=roots[j]
 if xx==e:return None
 return e+(e-roots[(j+1)%3])*(e-roots[(j+2)%3])/(xx-e)
regular_x=set();words=0;kept=0
for m in product(range(-4,5),repeat=4):
 first=next((x for x in m if x),0)
 if first<0 or any((x-m[0])%2 for x in m):continue
 ht=sum(a*x*x for a,x in zip([4,6,6,12],m))
 if ht>(48 if (m[1] or m[2]) else 64):continue
 # m equals twice the four orthogonal generator coefficients.
 words+=1;odd=m[0]%2
 P=R if odd else None
 for k,Z in zip(m,G):P=add(P,mul((k-odd)//2,Z))
 for j in (-1,0,1,2):
  X=translated_x(P,j)
  if X is None:continue
  a=X/(4*F)-1
  if not regular(a):continue
  kept+=1
  regular_x.add(K(a))
expected={K(-1),K(-1)/4,K(0),h,3*h+2,9*h*h+12*h+2,12*h*h+12*h+2}
assert (words,kept)==(22,7) and regular_x==expected
print('Verified all 22 sign representatives and seven affine-regular abscissas.')

# The bound for each character trace leaves only a power-of-two saturation index.
# Specialize the four independent classes P0,P1,P2 and R at t=3.
def rational(w):
 w=K(w);return w.numer.evaluate(0,QQ(3))/w.denom.evaluate(0,QQ(3))
XX=[rational(P[0])/16 for P in [G[0],G[1],G[2],R]]
labels=[-1,2,3,7,11,19,61,1297,11447]
def mask(z):
 z=QQ(z);n=int(z.numerator*z.denominator);bits=int(n<0);n=abs(n)
 for i,l in enumerate(labels[1:],1):
  while n%l==0:n//=l;bits^=1<<i
 assert isqrt(n)**2==n
 return bits
def kum(x):
 roots=(0,377751,389424);v=[x-z for z in roots]
 if 0 in v:
  i=v.index(0);v[i]=v[(i+1)%3]*v[(i+2)%3]
 return mask(v[0])+(mask(v[1])<<len(labels))
span={0}
for x in [0,377751,*XX]:
 k=kum(x);span|={z^k for z in span}
assert len(span)==64
# At t=-1/4 denominators in these even-degree homogeneous values are squares.
a,b=-1,4
DD=b*b-3*a*a;HH=3*a*b*(b-a)*(3*a-b);FF=(6*HH+4*DD**2)**2-3*DD**4
factors=[FF,3*a*a-3*a*b+b*b,3*a*a+b*b,9*a**4-27*a**3*b+30*a*a*b*b-9*a*b**3+b**4,(FF-4*DD**4)//9,DD]
assert factors==[10128733,31,19,1429,1112721,13]
from sympy import factorint
assert [{p for p,e in factorint(f).items() if e%2 and p not in (2,3)} for f in factors]==[{10128733},{31},{19},{1429},{167,2221},{13}]
assert (6*DD*3*FF//9,6*DD*4*(FF-DD**4)//9)==(263347058,350139296)
tprime=(1-3*t)/(3*(1-t))
assert 1-3*tprime*tprime==2*D/(3*(1-t)**2)
assert 3*tprime*(1-tprime)*(3*tprime-1)/(1-3*tprime*tprime)**2==h
print('Verified two-saturation, the second injective specialization and the twist involution.')
