"""Verify the two normal-output identities and the exceptional binary calculation."""
import sympy as S

x, y, p, q, r, s, a, b, c, d = S.symbols('x y p q r s a b c d')
v = S.Matrix([x, y])
M = S.Matrix([[a,c],[b,d]])


def product(u, w):
    X = u[0]*w[0]
    Y = u[0]*w[1] + u[1]*w[0]
    Z = u[1]*w[1]
    return S.Matrix([p*X + q*Y + r*Z, q*X + r*Y + s*Z])


F = product(v,v)
H = x*F[1] - y*F[0]
assert S.expand(H-(q*x**3+(2*r-p)*x*x*y+(s-2*q)*x*y*y-r*y**3)) == 0
W = 5*(M*F).dot(F) - 4*product(M*v,v).dot(F)
# Work at x=1. With F=F1*v+H*(0,1), division by H is exact.
numerator = S.expand((W-F[0]**2*(M*v).dot(v)).subs(x,1))
quotient, remainder = S.div(numerator,S.expand(H.subs(x,1)), y)
assert S.simplify(remainder) == 0
rows = S.Poly(W.subs({q:1,r:0,s:0}),x,y)
required = [(p**2-4)*a+p*b+5*p*c+5*d, 8*p*a+2*b+(6-4*p**2)*c-4*p*d,
            12*a-12*p*c-8*d, -8*c, 0]
for i, row in enumerate(required):
    assert S.expand(rows.coeff_monomial(x**(4-i)*y**i)-row) == 0
assert S.simplify(required[0].subs({c:0,d:3*a/2,b:-p*a})-7*a/2) == 0
print("Verified the projective congruence and all five repeated-factor rows.")
