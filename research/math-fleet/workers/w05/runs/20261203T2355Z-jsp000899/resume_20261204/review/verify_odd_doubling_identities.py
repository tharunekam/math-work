"""Check both cleared polynomial identities in the doubled-angle redrawing."""
import sympy as s
x,y,u,t=s.symbols('x y u t',real=True)
z=x+s.I*y;v=u+s.I*t
D=x*x+y*y-x;E=u*u+t*t-u
W=z*z*(x-1);V=v*v*(u-1)
left=s.im((W*E-V*D)*s.conjugate(z-v)**2).expand()
right=2*(x*t-u*y)*((x-1)*t-(u-1)*y)*(t*D-y*E)
assert s.expand(left-right)==0
a,Z,B=s.symbols('a Z B')
quartic=(Z**2-a**2)*(a*B-1)**2-(a**2*B**2-1)*(Z-a)**2
assert s.expand(quartic-2*(Z-a)*(a*B-1)*(a**2*B-Z))==0
print('four-site factorization: exact polynomial identity')
print('quartic after w=z^2: exact polynomial identity')
