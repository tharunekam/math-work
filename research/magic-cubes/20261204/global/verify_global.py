"""Exact identities for fixed_ratio.md and determinant_orbit.md."""
from fractions import Fraction as F

import sympy as sp


def zero(polynomial):
    assert sp.factor(polynomial) == 0, polynomial


def symbolic_checks():
    t, h, x, y, u = sp.symbols("t h x y u")
    for root in (2, -2):
        constant = 2 - 4 * h**3
        a = constant + root
        z = t + 1/t
        y2 = t**6 + constant*t**3 + 1
        w2 = y2 * (t-sp.Integer(root)/2)**2 / t**4
        zero(w2 - (z-root)*(z**3-3*z+constant))
        xx = a/(z-root)
        yy2 = a**2*w2/(z-root)**4
        zero(yy2 - xx**3 - 9*xx**2 - 3*root*a*xx - a**2)
    w=sp.Symbol("w")
    d2=(w**4+18*w**2-27)/(8*w**3)
    r2=(w**2-9)/(4*w**2)
    slope=sp.cancel((d2-w)/(r2-1))
    r3=sp.cancel(slope**2/(w*w-1)-1-r2)
    d3=sp.factor(slope*(1-r3)-w)
    assert sp.Poly(sp.fraction(sp.factor((d2-d3).subs(w,w+3)))[0],w).all_coeffs()==[
        19,684,10260,82080,369360,886464,1135296,4478976,31726080,
        111974400,208272384,201553920,80621568]
    zero(d3-w*(w*w-9)*(w**6+225*w**4-405*w**2+243)/(27*(w*w-1)*(w*w+3)**3))
    assert 144**3*46 < F(7,2)**15
    a = 4*(1-h**3)
    field_x = -4*(1+h+h**2)
    # b2,b4,b6,b8 for the square-completed E(2,h).
    psi3 = 3*x**4 + 36*x**3 + 36*a*x**2 + 12*a**2*x
    zero(psi3.subs(x, field_x))
    zero(field_x**3 + 9*field_x**2 + 6*a*field_x + a**2
         + 48*h**2*(1+h+h**2)**2)
    # Doubling numerator from the tangent formula, eliminating Y².
    yy2 = x**3 + 9*x**2 + 6*a*x + a**2
    zero((3*x**2+18*x+6*a)**2 - 4*yy2*(9+2*x)
         - x*(x**3-12*a*x-8*a**2))
    b, c = sp.symbols("b c")
    z = (b*b+c*c)/(b*c)
    ad = b**3*c**3*(1-(z-2)**2*(2*z-1))
    zero((b**3+c**3)**2-4*ad-9*(b-c)**2*(b*b-b*c+c*c)**2)
    zero(b**3+c**3+3*(b-c)*(b*b-b*c+c*c)-2*(b**3+(b-c)**3))
    xx, yy = 4*x+12, 8*y+12*x+4*h**3
    hesse = yy**2 - (xx**3-27*xx**2+216*(1-h**3)*xx-432*(1-h**3)**2)
    quotient = y**2 + 3*x*y + h**3*y - x**3 + 15*h**3*x + h**3*(27+7*h**3)
    zero(hesse-64*quotient)
    # Modular Hesse coordinates with L normalized to 1 and z/L=u.
    k = 1/h
    lin = 1-k*u
    v2 = (-lin**3+3*k*u*lin**2-4*u**3)/3
    xx = 12*h**2*(k**3-1)*u
    yy2 = (36*h**3*(k**3-1))**2 * v2
    zero(yy2 - (xx**3-27*xx**2+216*(1-h**3)*xx-432*(1-h**3)**2))


def reciprocal_gluing_control():
    # A,B,C,D stand for the cubes of the four roots.
    A,B,C=sp.symbols("A B C")
    D=B+C-A
    K=A*D-B*C
    zero(C*D+B*D-A*D-D**2)
    zero(A*B+A*C-A*D-A**2)
    zero(C*D+A*C-A*D-(C**2-K))
    zero(A*B+B*D-A*D-(B**2-K))
    zero(B**2+C**2-2*K-A**2-D**2)
    zero(B**2-C**2-(A+D)*(B-C))
    T,z=sp.symbols("T z")
    alpha=(T-z)/(T-1)
    beta=(z-1)/(T**2*(T-1))
    forward=(T+1)*z-T
    complement=T+1-z
    backward=(T+1)*complement-T
    five=[backward/T**2,complement/T,1,z,forward]
    for k,cube in enumerate(five):
        zero(cube-alpha-beta*T**k)
    for i in range(3):
        for j in range(3):
            zero(T**j*five[i+2-j]-alpha*T**j-beta*T**(i+2))
    aa,bb,cc,dd=1,9,10,12
    k=(aa*dd)**3-(bb*cc)**3
    g,h=bb**6-k,cc**6-k
    assert (g,h)==(1258713,1727272)
    assert 107**3<g<108**3 and 119**3<h<120**3

def taxicab_control():
    a, b, c, d = map(F, (1, 9, 10, 12))
    for a,b,c,d in ((a,b,c,d),(b,a,d,c)):
        q = a*d/(b*c)
        B,C = q*b/d,q*c/d
        assert (B**3-1)*(C**3-1) == 1-q**3
        t,y = b/c,(a**3-d**3)/c**3
        assert y**2 == t**6+(2-4*q**3)*t**3+1
        z = t+1/t
        for root in (-2,2):
            A = 2-4*q**3+root
            w = y*(t-F(root,2))/t**2
            X,Y = A/(z-root), A*w/(z-root)**2
            assert X and Y and Y**2 == X**3+9*X**2+3*root*A*X+A**2


def orbit_control():
    a,b,c,d,e,f = map(F,(9,262,354,18,393,118))
    assert a*b*c==d*e*f and a**3+b**3+c**3==d**3+e**3+f**3
    k = a/(e*f)
    x,y,z,w = (k*t for t in (e,b,c,f))
    p1,p2 = x**3-1,z**3-1
    q2 = (y**3-1)/p1
    assert w**3==1+p2*q2
    p=97
    def mod(t):
        return t.numerator*pow(t.denominator,-1,p)%p
    i,j,l = map(mod,(p1,p2,q2))
    assert (i,j,l)==(76,68,91)
    cubes = {t**3%p for t in range(p)}
    assert l not in cubes and i*pow(j,-1,p)%p not in cubes
    for s in range(1,p):
        inv=pow(s,-1,p)
        assert not all(t%p in cubes for t in (1+s*i,1+s*j,1-inv,1-l*inv))


if __name__=="__main__":
    symbolic_checks()
    reciprocal_gluing_control()
    taxicab_control()
    orbit_control()
    print("Four elliptic quotient maps, flexes, doubling formula, FLT factorization, isogeny target, four reciprocal-gluing identities, taxicab control, and 97-adic orbit obstruction verified.")
