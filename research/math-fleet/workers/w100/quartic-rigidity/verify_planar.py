"""Symbolic certificates for the planar quartic midpoint rigidity calculation."""
import sympy as S
from sympy import Matrix as V

x, y, b, c = S.symbols('x y b c', real=True)
z = V([x, y])
A = S.symbols('a0:4')
B = S.symbols('b0:4')


def pair(F, u, v):
    p, q, r, s = F
    xx = u[0]*v[0]
    xy = u[0]*v[1] + u[1]*v[0]
    yy = u[1]*v[1]
    return V([p*xx + q*xy + r*yy, q*xx + r*xy + s*yy])


def J(d, u, v):
    return pair([d[0]*a + d[1]*bb for a, bb in zip(A, B)], u, v)


def matrix(F):
    w = pair(F, z, z)
    out = 2*pair(F, z, J(z,z,z)) + 5*J(w,z,z) - 4*J(z,z,w)
    equations = [S.Poly(component,x,y).coeff_monomial(x**(4-i)*y**i)
                 for component in out for i in range(5)]
    return V(equations).jacobian(A+B)


def minor(M, i, j):
    # Order by output, then ascending y-degree. A0 is already pivoted.
    sub = M.extract([k for k in range(1,10) if k not in (i,j)], range(1,8))
    return S.factor(sub.det(method='domain-ge'))


def same(left, right):
    assert S.expand(left-right) == 0, (left,right)


M = matrix([1,0,b,c])
same(minor(M,4,9), -64*b*(1+2*b)*(5*b-1)*(2*b*b+4*b-7)*(34*b*b-13*b-5))
N = M.subs(b,S.Rational(1,5))
same(minor(N,1,2), S.Rational(3360,5**7)*(192+5460*c**2+7625*c**4))
N = M.subs(b,-S.Rational(1,2))
same(minor(N,5,9),4590*c*(2*c**2-1))
same(minor(N,4,5),51*(289-886*c**2+616*c**4))
for v in [S.sqrt(2)/2, -S.sqrt(2)/2]:
    E = N.subs(c,v)
    k = V([0,14*v,-8,12*v,26*v,-5,0,10])
    assert E.rank() == 7 and (E*k).applyfunc(S.simplify) == S.zeros(10,1)
    same((x-v*y)**2*(x+2*v*y), x**3-S.Rational(3,2)*x*y*y+v*y**3)

for F,k in [([1,0,0,0],[0,0,0,0,0,0,0,1]),
            ([0,1,0,0],[-8,0,1,0,0,4,0,2])]:
    E = matrix(F)
    assert E.rank() == 7 and E*V(k) == S.zeros(10,1)

p,q,r,s = h = S.symbols('p q r s',real=True)
U = p*p+3*q*q+3*r*r+s*s
Vtrace = (p+r)**2 + (q+s)**2
discriminant = S.discriminant(p*x**3+3*q*x*x+3*r*x+s, x)
tangent_test = (U-3*Vtrace)*(p*s-q*r)


def gradient_at(P, coeff):
    at = dict(zip(h,coeff))
    return tuple(S.diff(P,t).subs(at) for t in h)


assert gradient_at(tangent_test,[1,0,0,0]) == (0,0,0,-2)
assert gradient_at(discriminant,[0,1,0,0]) == (0,0,0,-108)
l,m = S.symbols('l m',real=True)
for F in [(l*x+m*y)**3, (l*x+m*y)**2*(-m*x+l*y)]:
    P = S.Poly(F,x,y)
    co = [P.coeff_monomial(x**(3-i)*y**i)/S.binomial(3,i) for i in range(4)]
    sub = dict(zip(h,co))
    same(discriminant.subs(sub, simultaneous=True),0)
    same(tangent_test.subs(sub, simultaneous=True),0)
print("Verified the planar quartic minors, orbit kernels and transverse derivatives.")
