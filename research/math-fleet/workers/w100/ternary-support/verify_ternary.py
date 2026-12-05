"""Check the exceptional ternary cubic contractions over exact polynomial rings."""
import sympy as S

x,y,z,h,k,c = S.symbols('x y z h k c', real=True)
a,b,u,d,e,v,p,q,l = entries = S.symbols('a b u d e v p q l', real=True)
M = S.Matrix(3,3,entries)
X = S.Matrix([x,y,z])
I = S.eye(3)
g11,g12,g13,g22,g23,g33 = S.symbols('g11 g12 g13 g22 g23 g33')
G = S.Matrix([[g11,g12,g13],[g12,g22,g23],[g13,g23,g33]])


def rows(f, gram):
    gradient = S.Matrix([f.diff(i) for i in X])
    contraction = 5*M.T*gradient - 2*gradient.jacobian(X)*M*X
    return S.Poly((contraction.T*gram*gradient)[0], *X)


def sub(f, values):
    return S.factor(S.sympify(f).subs(values, simultaneous=True))


def check(f, expected):
    assert S.expand(f-expected) == 0, (f,expected)


def coefficient(R, monomial, values, expected):
    check(sub(R.coeff_monomial(monomial),values),expected)


def pivot(R, monomials, variables, allowed_factors=()):
    equations = S.Matrix([R.coeff_monomial(mon) for mon in monomials])
    value = S.factor(equations.jacobian(variables).det())
    coefficient, factors = S.factor_list(value)
    assert coefficient != 0 and all(factor in allowed_factors for factor, _ in factors), value


R = rows(z*(x*x+y*y+2*h*x*z+c*z*z), I)
pivot(R, (x**4,x**3*y,y**4,x*y*y*z,y**3*z), (a,d,e,u,v))
base = {e:5*l/4, a:5*l/4-2*h*p, d:-b-2*h*q,
        u:(-2*h*l+(12*c-2-16*h*h)*p)/6, v:(8*h*b+(12*c-2)*q)/6}
for mon in (x**4,x**3*y,y**4,x*y*y*z,y**3*z):
    coefficient(R,mon,base,0)
check(sub(R.coeff_monomial(x*x*z*z)-R.coeff_monomial(y*y*z*z),base),-16*h*p)
coefficient(R,x*y*z*z,base,-16*h*q)
at_zero = {s:sub(t,{h:0}) for s,t in base.items()} | {h:0}
coefficient(R,y*y*z*z,at_zero,(7+3*c)*l)
coefficient(R,z**4,at_zero,9*c*c*l)
base0 = {s:sub(t,{h:0,l:0}) for s,t in base.items()} | {h:0,l:0}
coefficient(R,x*z**3,base0,8*(c+S.Rational(1,3))*p)
coefficient(R,y*z**3,base0,8*(c+S.Rational(1,3))*q)
base = {s:sub(t,{p:0,q:0}) for s,t in base.items()} | {p:0,q:0}
coefficient(R,y*z**3,base,-56*h*b/3)
coefficient(R,y*y*z*z,base,(7+3*c-2*h*h/3)*l)
coefficient(R,z**4,base,(35*h*h/3-2*h*h*c+9*c*c)*l)

R = rows(z*(x*x+2*h*x*z+2*k*y*z+c*z*z), I)
pivot(R, (x**4,x**3*y,x*x*y*y,x*x*y*z), (q,b,a,e), (k,))
reduced = {q:0,b:-2*k*p,a:5*l/4-2*h*p,e:3*l/2+2*h*p}
for mon in (x**4,x**3*y,x*x*y*y,x*x*y*z):
    coefficient(R,mon,reduced,0)
check(sub(R.coeff_monomial(x*y*z*z)/(8*k)-R.coeff_monomial(x**3*z)/2,reduced),6*p)
reduced = {q:0,b:0,p:0,a:5*l/4,e:3*l/2,d:(3*u+h*l)/(4*k),v:(-h*u-3*c*l/2)/k}
for mon in (x**3*z,y*z**3):
    coefficient(R,mon,reduced,0)
coefficient(R,x*x*z*z,reduced,7*l)
coefficient(R,x*z**3,{i:sub(t,{l:0}) for i,t in reduced.items()} | {l:0},7*u)

R = rows(x*x*z+y**3,G)
reduced = {u:0}
coefficient(R,x*y*z*z,reduced,-8*(g11*b+3*g12*v))
coefficient(R,y**3*z,reduced,-12*(g12*b+3*g22*v))
coefficient(R,x*x*z*z,reduced | {b:0,v:0},2*(6*a-4*l)*g11)
reduced |= {b:0,v:0,l:3*a/2}
coefficient(R,y**4,reduced,3*(15*g12*d+3*g22*e))
coefficient(R,x*y*y*z,reduced,2*(15*g11*d+3*g12*e))
reduced |= {d:0,e:0}
coefficient(R,x*x*y*z,reduced,-8*q*g11)
reduced |= {q:0}
coefficient(R,x**3*z,reduced,2*(g11*p+7*a*g13/2))
coefficient(R,x**4,reduced,g13*p+7*a*g33/2)

R = rows(z*(x*y+c*z*z),G)
D,A,B = 5*l-2*a-2*e, 5*a-2*e-2*l, 5*e-2*a-2*l
reduced = {b:0,d:0,p:0,q:0}
coefficient(R,x*x*y*y,reduced,D*g33)
coefficient(R,x*y*y*z,reduced,g13*(A+D)+3*u*g33)
coefficient(R,y*y*z*z,reduced,A*g11+3*u*g13)
coefficient(R,x*x*y*z,reduced,g23*(B+D)+3*v*g33)
coefficient(R,x*x*z*z,reduced,B*g22+3*v*g23)
print("Verified circular, tangent, cuspidal and transverse ternary normal-output identities.")
