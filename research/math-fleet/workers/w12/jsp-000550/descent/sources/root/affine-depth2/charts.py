"""Exact boundary Mumford data and normalized local primitives for the six abelian coordinates."""
from fractions import Fraction as F
from pathlib import Path
import json,math
import sympy as sp
t,a=sp.symbols('t a');f=lambda v:9*v**6+32*v**5-100*v**3+32*v+36
def red(x):return sp.rem(sp.expand(x),a**5-2,a)
def inverse(x):return sp.invert(x,a**5-2,a)
z0=red(5*(a**3-2));z1=red(sp.diff(f(t),t).subs(t,a)*inverse(2*z0))
pol=red(sp.rem(f(t)-(z0+z1*(t-a))**2,(t-a)**2,t));assert pol==0
# Relative finite root traces S_j(t)=sum alpha^j/(t-alpha).
def S(j):
 if j>=5:return 2*S(j-5)
 return (5*t**4 if j==0 else 10*t**(j-1))/(t**5-2)
def trace_s(j):
 H=sp.Poly(a**5-2,a);num=sp.rem((t**4+t**3*a+t*t*a*a+t*a**3+a**4)*a**j,a**5-2,a)
 return sp.cancel(5*sp.Poly(num,a).nth(0)/(t**5-2))
for j in range(8):assert sp.cancel(S(j)-trace_s(j))==0
# t=t*+u, z is the branch at the true overlap: differential = f(u)du.
P=37;N=16;t0=F(8,7);zstar=F(-822,343);assert zstar*zstar==f(t0)
def padd(A,B):return [x+y for x,y in zip(A,B)]
def scl(k,A):return [k*a for a in A]
def mul(A,B):return [sum(A[i]*B[n-i]for i in range(n+1))for n in range(N)]
def inv(A):
 out=[1/A[0]]
 for i in range(1,N):out.append(-sum(A[j]*out[i-j]for j in range(1,i+1))/A[0])
 return out
def series(ex):
 vals=sp.Poly(ex,t).all_coeffs();A=[F(0)]*N
 for h in vals:
  A=mul(A,T);A[0]+=F(h)
 return A
T=[t0,F(1)]+[F(0)]*(N-2)
D=series(f(t));Z=[zstar]
for n in range(1,N):Z.append((D[n]-sum(Z[i]*Z[n-i]for i in range(1,n)))/(2*zstar))
assert mul(Z,Z)==D
iz=inv(Z);rows=[iz,mul(T,iz)];den=inv(series(t**5-2))
def st(j):return mul(den,series(sp.cancel(S(j)*(t**5-2))))
for j in range(1,5):rows.append(scl(F(1,2),padd(st(j),mul(iz,scl(5,padd(st(j+3),scl(-2,st(j))))))))
def mod(x):return x.numerator*pow(x.denominator,-1,P)%P
def rank(R):
 R=[r.copy()for r in R];k=0
 for j in range(len(R[0])):
  idx=next((l for l in range(k,len(R)) if R[l][j]%P),None)
  if idx is None:continue
  R[k],R[idx]=R[idx],R[k];a=pow(R[k][j],-1,P);R[k]=[(x*a)%P for x in R[k]]
  for l in range(len(R)):
   if l!=k:R[l]=[(x-R[l][j]*y)%P for x,y in zip(R[l],R[k])]
  k+=1
  if k==len(R):break
 return k
primitives=[[mod(v/(i+1))for i,v in enumerate(A)]for A in rows]
ranks=[rank([r[:h]for r in primitives])for h in range(1,1+N)]
assert ranks[-1]==6
print(json.dumps(dict(boundary_field='a^5-2',signed_boundary_ordinate=str(z0),ordinate_Taylor_coefficient=str(z1),mumford_u='(t-a)^2',divisibility_remainder=str(pol),prime=P,base_t=str(t0),base_z=str(zstar),local_coordinate='u=t-8/7',constant_terms_zero=True,primitive_coefficients_mod37_orders_1_through_16=primitives,prefix_ranks_mod37=ranks,unknown_central_height_coordinate_computed=False,original_solved=False),indent=2))
