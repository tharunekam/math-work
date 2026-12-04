"""Check the invariant differential and signed infinity without the inverse elliptic chart."""
from fractions import Fraction
import json
import sympy as z
s,w,r,l,t,c=z.symbols("s w r l t c",nonzero=True)
G=lambda v:v*(v-8)*(v-24)
F=G(w)-r*G(s)
U=(4*r*w*w-2*r*r*s*s-48*r*w+48*r*r*s+3*r*w*s)/(w*w)
V=((U*U-4*r*r)*w-(3*r*U+6*r**3)*s)/(2*r*s)
def ident(v):
    v=z.cancel(v)
    # In this exterior chart s>=48, so G(s) does not vanish.
    num,den=z.fraction(v)
    assert z.cancel(num.subs(r,G(w)/G(s)))==0
    assert z.cancel(den.subs(r,G(w)/G(s)))!=0
ident(V**2-U**3+8*r*U**2-5*r*r*U-r*r*(9*r*r+32*r+9))
ident(z.diff(G(w),w)*z.diff(U,s)+r*z.diff(G(s),s)*z.diff(U,w)-16*V)
poly=z.expand(t**3*F.subs({s:1/t,w:l/t}))
assert poly==z.expand(l**3-r-32*(l*l-r)*t+192*(l-r)*t*t)
# At the pole l=c, c^3=r, implicit differentiation in t=1/s fixes the sheet.
subs={t:0,l:c,r:c**3}
dl0=z.cancel(-z.diff(poly,t).subs(subs)/z.diff(poly,l).subs(subs))
h0=z.cancel((3*c*c*dl0-16*(c*c-c**3))/8)
assert h0==z.expand(2*(c*c-c**3))
u0=z.cancel(U.subs({s:1/t,w:l/t})).subs(subs).expand()
assert u0==z.expand(4*c**3-2*c**4+3*c*c)
finite_s=z.cancel(6*(c-c**3)/(c*c-c**3))
assert z.cancel(finite_s-6*(c+1)/c)==0
loc=[]
for a,b,u,v in [(1,2,17,19),(1,2,33,37),(2,5,13,15)]:
    q={s:u*u-1,w:v*v-1,r:z.Rational(b,a)}
    x,y=z.cancel(a*a*U.subs(q)),z.cancel(a**3*V.subs(q))
    assert y*y==x**3-8*a*b*x*x+5*a*a*b*b*x+a*a*b*b*(9*b*b+32*a*b+9*a*a)
    loc.append({"doubled_centers":[u,v],"integral_Weierstrass_coordinates":[str(x),str(y)]})
print(json.dumps({"verified_direct_map":True,"verified_direct_derivative":True,
     "finite_denominators":["s","w","r"],"signed_quartic_pole":"2(c^2-c^3)",
     "other_point_same_slope":"X=1+6(c+1)/c","actual_controls":loc},indent=2))
