"""Independently check the endpoint and odd coefficients in the conic exclusion."""
import sympy as s

t,u=s.symbols('t u')
X,Y=s.symbols('X Y')
omega=(-1+s.sqrt(-3))/2
linear={X:1-s.sqrt(-3)*t,Y:1+s.sqrt(-3)*t}
odd=u*X**2-X*Y+u*Y**2
even=-X**2+u*X*Y-Y**2
p=[None]
for i in (0,1,2):
    var={X:omega**i*X,Y:omega**(2*i)*Y}
    p += [s.expand(-f.subs(var,simultaneous=True).subs(linear)) for f in (odd,even)]
p += [s.factor(-f.subs(linear)) for f in
      (((2*u+u**3)*(X**2+Y**2)+(1+5*u**2)*X*Y)/(1-u**2),
       -((1+2*u**2)*(X**2+Y**2)+(5*u+u**3)*X*Y)/(1-u**2))]
def C(i):
    return p[i]**3*(u if i%2==0 else 1)
assert s.cancel(C(1)+C(2)-C(3)-C(4))==0
assert s.cancel(C(1)+C(2)-C(5)-C(6))==0
assert s.cancel(C(4)-C(5)-C(7)-C(8))==0
assert s.cancel(C(6)-C(3)-C(7)-C(8))==0
A=u**6+69*u**4+129*u**2+17
B=17*u**6+129*u**4+69*u**2+1
table={(1,7):(u*A,u*A),(2,8):(-u*A,-u*A),
       (1,8):(-B,B),(2,7):(B,-B)}
for (i,j),(lo,hi) in table.items():
    R=s.Poly(s.cancel((1-u**2)**3*(C(4)-C(i)-C(j))),t)
    assert s.cancel(R.TC()/(u+1)**3-lo)==0
    assert s.cancel(R.LC()/(27*(u-1)**3)-hi)==0
    for degree in (1,3,5):
        ck=s.Poly(p[4]**3,t).nth(degree)
        assert s.cancel(R.nth(degree)-(1-u**2)**3*u*ck)==0
print('Four independent coefficient identities and all four equal-sum checks passed.')
