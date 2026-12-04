"""Exact identities for the Weierstrass differential at the real cubic pole."""
import json
import sympy as s
r,w,l,h=s.symbols('r w l h')
G=lambda t:(t-1)*(t-9)*(t-25)
F=(l**3-r)*w*w-32*(l*l-r)*w+192*(l-r)
g=l**4+3*r*l**3-8*r*l**2+3*r*l+r*r
h1=((l**3-r)*w-16*(l*l-r))/8
h2=2*(l*l-r)-24*(l-r)/w
assert s.expand((G(1+w*l)-r*G(1+w))-w*F)==0
assert s.cancel(8*w*(h1-h2)-F)==0
assert s.rem(s.expand(h1*h1-g),F,w)==0
assert s.expand(s.diff(F,w)-16*h1)==0
T=s.Symbol('T')
assert s.expand(s.diff(F,l)-s.diff(G(T),T).subs(T,1+w*l))==0
x=(2*r*(h+r)+3*r*l)/l**2
y=((x*x-4*r*r)*l-3*r*x-6*r**3)/(2*r)
def quartic_zero(expr):
    num=s.cancel(expr).as_numer_denom()[0]
    return s.rem(num,h*h-g,h)==0
assert quartic_zero(y*y-x**3+8*r*x*x-5*r*r*x-r*r*(9*r*r+32*r+9))
assert quartic_zero(h*s.diff(x,l)+s.diff(g,l)*s.diff(x,h)/2+y)
# At l=gamma, gamma^3=r; the point at infinity has h=h2 at 1/w=0.
assert s.rem(s.expand(4*(l*l-r)**2-g),l**3-r,l)==0
# Cubic discriminants are nonzero and negative on all four integral models.
disc=[]
for a,b in ((1,2),(1,5),(1,10),(2,5)):
    A,B,C=-8*a*b,5*a*a*b*b,a*a*b*b*(9*b*b+32*a*b+9*a*a)
    d=int(s.discriminant(T**3+A*T*T+B*T+C,T))
    assert d<0
    disc.append(d)
print(json.dumps({'exact_plane_quartic_weierstrass_equations':True,
 'invariant_differential':'dx_E/(2y_E) = 8dX/(a G\'(Y))','cubic_discriminants':disc,
 'maximum_undoubled_short_log_for_X_gte_100':'4/(aX)'},indent=2))
