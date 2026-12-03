"""Exact checks for the polynomial and matrix identities in the characteristic proofs."""

import sympy as sp


def zero(expression):
    assert sp.simplify(expression) == 0, expression


x, y, z, t, a, b, c, f, r, lam = sp.symbols("x y z t a b c f r lam", real=True)
h = sp.Matrix([x, y, z])
u = sp.Matrix([1, sp.I*t, 0])
e = sp.eye(3)[:, 0]
axis_f = sp.eye(3)[:, 1]

# Build the cubic first and derive k and its multiplication matrices by differentiation.
F = a*x**3 + 3*b*x*x*y + 3*c*x*y*y + f*y**3 + 3*r*(x*x+y*y)*z/2 + z**3
k = sp.Matrix([sp.diff(F, var)/3 for var in h])
m = sp.Matrix([a+sp.I*t*b, f-sp.I*c/t, r])
rel = {a:(2+t**-2)*c, f:(2+t**2)*b}
zero((u.dot(k) - u.dot(h)*m.dot(h)).subs(rel))
m = m.subs(rel)
k = k.subs(rel)


def T(v):
    return 3*k.jacobian(h).subs(dict(zip(h, v))) - 10*v*m.T


beta = u.dot(m)
zero(T(u).charpoly(lam).as_expr().subs(sp.Symbol("lam"), lam) -
     lam*(lam**2 + 4*beta*lam + 21*(u.dot(u)*m.dot(m)-beta**2)))
imag_ratio = sp.im(u.dot(u)*m.dot(m)) / sp.im(beta**2)
zero(imag_ratio + (1-t*t)**2/((3*t*t+1)*(3+t*t)))
Fbranch = (2+t*t)*b
zero(T(axis_f).subs(c, 0).charpoly(lam).as_expr().subs(sp.Symbol("lam"), lam) -
     (lam-6*b)*(lam**2+4*Fbranch*lam+21*r*r))

# Real-characteristic slope matrix and the invariant cubic contraction.
s, v, alpha, A = sp.symbols("s v alpha A", real=True)
mat = sp.Matrix([[-4*A, -14*alpha], [6*alpha, 0]])
zero(mat.charpoly(lam).as_expr().subs(sp.Symbol("lam"), lam) -
     (lam**2+4*A*lam+84*alpha*alpha))
invariant = 3*s*s+7*v*v
zero(-14*v*sp.diff(invariant, s)+6*s*sp.diff(invariant, v))

# Check the degree-three resonance list independently of its lower bound.
resonance = {
    (25-sp.Rational(15+2*(p+q), p-q)**2)/21
    for p in range(4) for q in range(4-p) if p != q
}
assert max(resonance) == sp.Rational(-8, 7)
print("Characteristic-factor, linear-field, sign-ratio, and resonance checks passed.")
