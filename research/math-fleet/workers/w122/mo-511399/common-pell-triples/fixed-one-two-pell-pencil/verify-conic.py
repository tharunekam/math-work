from sympy.polys.fields import field
from sympy import QQ
from math import isqrt
from itertools import product
import json
K,t=field('t',QQ)
one=K.one
D=5-t*t
H=2*t*(3-t)*(3*t-5)
h=H/D**2
v=(-t*t+6*t-5)/D
s=(3*t*t-10*t+15)/D
c=25*h*h+35*h+11
F=25*H**2+35*H*D**2+11*D**4
p=F;q=2*(F-D**4)
xs=[0,h,5*h+4,4]
ys=[1,(h+1)*(5*h+1)*v,5*(h+1)*(5*h+3)*s,15*v*s]
G=[(2*F*(1+x),2*F*D**2*y) for x,y in zip(xs,ys)]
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
assert (A[0].numer.degree(),A[0].denom.degree())==(20,12)
# The private sign of this half fixes the coefficient-word convention only.
x,y=A;r=[sqrt(x-e) for e in (0,p,q)]
if r[0]*r[1]*r[2]!=-y:r[0]=-r[0]
b=r[0]*r[1]+r[0]*r[2]+r[1]*r[2];R=(x+b,-y-sum(r)*b)
assert add(R,R)==A
assert (R[0].numer.degree(),R[0].denom.degree())==(8,0)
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
 if m[3] or first<0 or any((x-m[0])%2 for x in m):continue
 ht=sum(a*x*x for a,x in zip([4,6,6,12],m))
 if ht>(48 if (m[1] or m[2]) else 64):continue
 # m equals twice the four orthogonal generator coefficients.
 words+=1;odd=m[0]%2
 P=R if odd else None
 for k,Z in zip(m,G):P=add(P,mul((k-odd)//2,Z))
 for j in (-1,0,1,2):
  X=translated_x(P,j)
  if X is None:continue
  a=X/(2*F)-1
  if not regular(a):continue
  kept+=1
  regular_x.add(K(a))
assert (words,kept)==(11,6)
assert regular_x=={K(-1),K(-1)/2,K(0),h,5*h+4,(c-3)/2}

from sympy import factorint
def Kummer(P):
 x=P[0];roots=(K.zero,p,q);vals=[x-e for e in roots]
 if K.zero in vals:
  i=vals.index(K.zero);vals[i]=vals[(i+1)%3]*vals[(i+2)%3]
 bits=set()
 for idx,f in enumerate(vals[:2]):
  for raw in (f.numer,f.denom):
   co,fac=raw.factor_list()
   if co<0:bits^={(idx,'-')}
   for prime,e in factorint(abs(int(co.numerator*co.denominator))).items():
    if e%2:bits^={(idx,'p'+str(prime))}
   for F0,e in fac:
    if e%2:bits^={(idx,str(F0))}
 return frozenset(bits)
group={frozenset()}
for P in [(K.zero,K.zero),(p,K.zero),*G[:3],R]:
 k=Kummer(P);group|={j^k for j in group}
assert len(group)==64

from sympy import symbols, factor_list, Poly, gcd as poly_gcd
from fractions import Fraction
T=symbols('T')
Dt=5-T*T;Ht=2*T*(3-T)*(3*T-5);Ft=25*Ht**2+35*Ht*Dt**2+11*Dt**4
forms=[factor_list(z) for z in (Ft,2*(Ft-Dt**4),Ft-2*Dt**4)]
assert [int(c) for c,_ in forms]==[1,20,1]
assert [[int(Poly(f,T).degree()) for f,e in ff] for c,ff in forms]==[[4,4],[2,2,2,2],[8]]
for cont,ff in forms:
 for f,e in ff:assert e==1 and Poly(f,T).is_irreducible
def core(z):
 z=Fraction(z)
 return frozenset(int(p) for p,e in factorint(abs(z.numerator*z.denominator)).items() if e%2 and p not in (2,5))
def independent(vs):
 group={frozenset()}
 for v in vs:group|={g^v for g in group}
 return len(group)==2**len(vs)
def spec(k,a,b,want):
 x=Fraction(a,b);d=5*b*b-a*a;hh=2*a*b*(3*b-a)*(3*a-5*b);f=25*hh*hh+35*hh*d*d+11*d**4
 parts=[[core(poly.subs(T,sp.Rational(a,b))) for poly,e in ff] for cnt,ff in forms]
 extra=[core(d)] if k else []
 for i,j in [(0,1),(0,2),(1,2)]:assert independent(parts[i]+parts[j]+extra)
 p=f*(k*d if k else 1);q=2*(f-d**4)*(k*d if k else 1)
 if q<0:p,q=p-q,-q
 from math import gcd
 G=1
 for l,e in factorint(gcd(p,q)).items():G*=l**(e//2)
 assert [p//G**2,q//G**2]==want
import sympy as sp
spec(0,8,5,[87212651,146733620])
spec(1,-1,3,[24676069,48063730])
spec(5,-5,8,[82978025449,164526202300])
hh=sp.symbols('h');cc=25*hh**2+35*hh+11;dd1=2*hh+1;dd2=10*hh+9
for x,dd,y in [(0,1,1),(hh,dd1,(hh+1)*(5*hh+1)),(5*hh+4,dd2,5*(hh+1)*(5*hh+3)),(4,dd1*dd2,15)]:
 assert sp.expand((1+x)*(1+2*x)*(1+cc*x)-dd*y**2)==0
# The I2 collisions are at c=0,1,2; at c=2 their node is dc.
surface=[]
for x,d,chi in [(0,1,1),(hh,dd1,2),(5*hh+4,dd2,2),(4,dd1*dd2,2)]:
 X=2*d*cc*(1+x);I2=sum(int(sp.degree(poly_gcd(z,w),hh)) for z,w in [(cc,X),(cc-1,X),(cc-2,X-d*cc)])
 inf=max(0,int(sp.degree(X,hh))-2*chi)//2;i0=int(sp.degree(d,hh))
 surface.append(2*chi+2*inf-Fraction(I2,2)-i0)
assert surface==[1,Fraction(3,2),Fraction(3,2),1]
print('Verified the rank-four generators, eleven nonconstant coefficient orbits and all three injective specializations.')
