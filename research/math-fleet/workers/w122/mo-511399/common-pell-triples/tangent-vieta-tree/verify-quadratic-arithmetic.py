"""Exact symbolic certificates for ArithmeticQuadraticBaseChanges.md."""
import json
from pathlib import Path
import runpy
import sympy as s

HERE=Path(__file__).resolve().parent
DATA=json.loads((HERE/"quadratic-arithmetic-certificate.json").read_text())
v,h,k,j,m,delta,d,r,L,z,t=s.symbols("v h k j m delta d r L z t")

def zero(value):
    assert s.cancel(value)==0

def polynomial(coefficients,variable):
    return sum(s.Integer(a)*variable**(len(coefficients)-1-i)
               for i,a in enumerate(coefficients))

def bivariate(rows):
    return sum(polynomial(row,h)*k**i for i,row in enumerate(rows))

def squarefree_degree(expression):
    _,factors=s.sqf_list(s.Poly(s.cancel(expression),v))
    return sum(f.degree() for f,multiplicity in factors if multiplicity%2)

# Previously published double-root arithmetic case.
runpy.run_path(str(HERE/"verify-quadratic-base-changes.py"))

# A scalar-square C forces affine dependence.
U=h*v*v+j*v+m
X=k*(v*v+delta)
P=v*U/h+delta*(v+j/h)/2
difference=s.expand(P*P-(U/h)**2*(v*v+delta))
zero(difference+delta*m*U/h**2-delta**2*(v+j/h)**2/4)
zero(s.Poly(difference,v).coeff_monomial(v*v)+delta*m/h-delta**2/4)
zero(s.Poly(difference.subs(m,h*delta/4),v).coeff_monomial(v)-delta**2*j/(4*h))

# The unique possible common quadratic of B,C and its reflection.
a=-5/r
b=(r*r+2*r+5)/(4*r)
g0=(5-r*r)/20
U=a*v*v+b
G=v*v+v+g0
H=v*v-v+g0
X=U-2+L*G
c=a+L
zero(U*U-U-1-a*a*G*H)
Bquot=L*(U+1)+a*a*H
Cquot=L*U*U+(U-1)*a*a*H
zero(1+(U+1)*X-G*Bquot)
zero(1+U*U*X-G*Cquot)
R=v*v-a*v/(2*c)+(b-1)/a
error=s.Poly(s.cancel(Cquot/(a*a*c)-R*R),v)
forced_L=5*(r-5)*(r*r-2*r+5)/(4*r*r*(r*r+5))
zero(error.coeff_monomial(1).subs(L,forced_L))
numerator=s.factor(s.together(error.coeff_monomial(v*v).subs(L,forced_L))).as_numer_denom()[0]
assert s.factor(numerator)==-16*r**4*(2*r*r-2*r+5)

# Both canceled A endpoints at U=-1,+1.
zz=v*(v-1)
U=h*zz+2*v-1
X=k*zz-1
correction=(h*h*zz+2*h*(2*v-1)+4)/k
zero((1+U*U*X)/(1+X)-U*U+correction)
equation=s.Poly(s.expand(2*d*U-d*d-correction),v)
zero(equation.coeff_monomial(v*v)-h*(2*d-h/k))
zero(equation.coeff_monomial(v).subs(d,h/(2*k))+2*h/k)

# A common G cannot accompany both mixed U=0,-1 endpoints.
w=2*z+(5-r)/10
first=20*z*z-r*r-2*r-5
second=20*w*w-r*r-6*r-5
linear=10*(5-r)*z+4*r*r+25
zero(second-4*first-s.Rational(4,5)*linear)
zero(first.subs(z,(4*r*r+25)/(10*(r-5)))
     -r*r*(11*r*r+40*r+150)/(5*(r-5)**2))

# One canceled endpoint U=-1 with B a square.
general_h=t*t*k
general_j=t*t*k/(t+1)
general_U=general_h*v*v+general_j*v-1
general_X=k*v*(v-1)-1
general_Q=t*k*v*v-t*t*k*v/(2*(t+1))+1
general_error=s.Poly(s.cancel(1+(general_U+1)*general_X-general_Q**2),v)
assert general_error.degree()==2
zero(general_error.coeff_monomial(v*v)
     +k*t*(t+2)*(k*t*(t+2)+4*(t+1)**2)/(4*(t+1)**2))
zero((general_U-4*general_X-3).subs(t,-2))
kk=-4*(t+1)**2/(t*(t+2))
hh=t*t*kk
jj=t*t*kk/(t+1)
U=hh*v*v+jj*v-1
X=kk*v*(v-1)-1
Q=t*kk*v*v-t*t*kk*v/(2*(t+1))+1
zero(1+(U+1)*X-Q*Q)
u_num=-4*t*(t+1)*((t+1)*v*v+v)-(t+2)
x_num=-4*(t+1)**2*v*(v-1)-t*(t+2)
Cnum=s.expand(t*(t+2)**3+u_num*u_num*x_num)
zero(Cnum-t*(t+2)**3*(1+U*U*X))
P8=polynomial(DATA["p8"],t)
disc_expected=-2**36*t**10*(t-1)**2*(t+1)**30*(t+2)**14*(2*t+1)**2*P8
zero(s.discriminant(Cnum,v)-disc_expected)
for exponent in range(-2,5):
    for sign in (-1,1):
        assert P8.subs(t,sign*s.Rational(2)**exponent)!=0
for parameter in (s.Integer(1),s.Rational(-1,2)):
    assert squarefree_degree(((1+X)*(1+U*U*X)).subs(t,parameter))==6

# One canceled endpoint U=-1 with the common G.
U=a*v*v+b
D=10*z+3*r+5
shared_L=20/D
Bquot=L*(U+1)+a*a*H
zero(s.discriminant(Bquot,v).subs(L,shared_L)
     -125*(-r+10*z-15)*(-r+10*z+1)/(r*r*D*D))
conic=20*z*z-(r+1)*(r+5)
zero(conic.subs(z,(r+15)/10)+s.Rational(4,5)*(r*r-50))
zero(conic.subs(z,(r-1)/10)+s.Rational(4,5)*(r*r+8*r+6))

# The two mixed canceled-endpoint cases.
P18=polynomial(DATA["p18"],h)
P9=polynomial(DATA["p9"],h)
for endpoint in (1,-1):
    U=h*v*(v-1)+endpoint*v
    X=k*v*(v-1)-1
    B3=s.cancel((1+(U+1)*X)/v)
    C5=s.cancel((1+U*U*X)/(v-1))
    P=bivariate(DATA["mixed"][str(endpoint)]["P"])
    Q=bivariate(DATA["mixed"][str(endpoint)]["Q"])
    zero(s.discriminant(B3,v)-k*P)
    zero(s.discriminant(C5,v)-h**6*k*Q)
    expected=-256*h**15*(P18 if endpoint==1 else (h+8)**2*P9)
    zero(s.resultant(P,Q,k)-expected)
    if endpoint==-1:
        common=s.gcd(s.Poly(P.subs(h,-8),k),s.Poly(Q.subs(h,-8),k))
        zero(common.monic().as_expr()-k-s.Rational(64,27))
        specialized={h:-8,k:s.Rational(-64,27)}
        zero(B3.subs(specialized)-(8*v-5)**3/27)
        zero(C5.subs(specialized)+(8*v-3)**2*(64*v**3-64*v*v+19*v+3)/27)
        assert squarefree_degree((B3*C5).subs(specialized))==4
for coefficients,prime in ((DATA["p18"],3),(DATA["p9"],11)):
    assert int(coefficients[0])%prime
    for value in range(prime):
        result=0
        for coefficient in coefficients:
            result=(result*value+int(coefficient))%prime
        assert result
print("Verified every new symbolic coefficient certificate and rational-root exclusion.")
