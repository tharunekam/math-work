"""Exact identities for the exterior cubic, its quartic chart and Weierstrass model."""
import sympy as S
l,r,h,s,v=S.symbols("l r h s v")
F=(l**3-r)*s**2-32*(l**2-r)*s+192*(l-r)
G=lambda T:(T-1)*(T-9)*(T-25)
D=l**4+3*r*l**3-8*r*l**2+3*r*l+r*r
H=((l**3-r)*s-16*(l*l-r))/8
assert S.expand(G(1+l*s)-r*G(1+s)-s*F)==0
assert S.cancel(H-2*(l*l-r)+24*(l-r)/s-F/(8*s))==0
assert S.cancel((H**2-D)*64-F*(l**3-r))==0
def zero(z,poly,var):
    a,b=S.fraction(S.cancel(z))
    assert S.rem(a,poly,var)==0 and S.rem(b,poly,var)!=0
x=(2*r*(h+r)+3*r*l)/l**2
y=((x*x-4*r*r)*l-3*r*x-6*r**3)/(2*r)
zero(y*y-(x**3-8*r*x*x+5*r*r*x+r*r*(9*r*r+32*r+9)),h*h-D,h)
zero(S.diff(x,l)+S.diff(x,h)*S.diff(D,l)/(2*h)+y/h,h*h-D,h)
assert S.cancel((2*r*y+3*r*x+6*r**3)/(x*x-4*r*r)-l)==0
assert S.cancel((x*l*l-3*r*l)/(2*r)-r-h)==0
assert S.cancel(D-4*(l*l-r)**2+3*(l-r)*(l**3-r))==0
zero(x.subs(h,2*(l*l-r))-4*r+2*r*l-3*l*l,l**3-r,l)
assert S.expand(S.diff(F,l)-(3*(1+l*s)**2-70*(1+l*s)+259))==0
assert S.cancel(S.diff(F,s)-16*H)==0
X_direct=(4*r*v*v-2*r*r*s*s-48*r*v+48*r*r*s+3*r*v*s)/v**2
assert S.cancel(x.subs(h,2*(l*l-r)-24*(l-r)/s).subs(l,v/s)-X_direct)==0
# Expansion at the opposite point l=0, h=−r:
A,B,C=S.symbols("A B C")
ht=-r+A*l+B*l*l+C*l**3
coef=S.Poly(S.expand(ht*ht-D),l)
vals=S.solve([coef.nth(j) for j in range(1,4)],(A,B,C),dict=True)[0]
assert S.expand(x.subs(h,ht.subs(vals))).coeff(l,0)==S.Rational(9,4)+8*r
bx=S.Rational(9,4)+8*r
assert S.cancel(y.subs(h,ht.subs(vals))).subs(l,0).expand()==(-3*bx/2-3*r*r).expand()
print("Verified plane, quartic, Weierstrass and inverse maps, differentials, signed pole norm, and opposite origin.")

for a,b in [(1,2),(2,5),(1,5),(1,10)]:
    hits=[(x,y) for x in range(49,100) for y in range(x+1,4*x) if a*G(y)==b*G(x)]
    print("Small exterior integer solutions",a,b,hits)
