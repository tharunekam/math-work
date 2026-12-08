"""Independent exact checks for quadratic descent in the A075788 submission."""

import hashlib
import itertools
import json
from math import isqrt
from pathlib import Path

import sympy as sp


SOURCE = Path(__file__).with_name("oeis-a075788.R1.H3.R1.H2.lean")
EXPECTED = "a4b569dbe6910794e0a29d9f5abb6a703308abfd5a3c22249c2317ea78aecb71"
D = 82
ONE = (1, 0)
PLUS, INVERSE, CONJUGATE = (9, 1), (-9, 1), (9, -1)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c + D*b*d, a*d + b*c


def cube(z):
    return mul(mul(z, z), z)


def norm(z):
    a, b = z
    return a*a-D*b*b


def conjugate(z):
    return (z[0], -z[1])


def scale(n, z):
    return (n*z[0], n*z[1])


def vector(x, y, u, v):
    return (y*u+x*v, v)


def form(x, y, u, v):
    return y*u*u + 2*x*u*v + y*y*v*v


def mixed(x, y, u, v, s, t):
    return y*u*s + x*(u*t+v*s) + y*y*v*t


def quotient(x, y, u, v):
    return (x*u**3+3*y*y*u*u*v+3*x*y*u*v*v+(x*x+D)*v**3,
            -u**3+3*y*u*v*v+2*x*v**3)


def bridge_symbols():
    x, y, u, v, s, t = sp.symbols("x y u v s t")
    a = form(x, y, u, v)
    b = mixed(x, y, u, v, s, t)
    c = form(x, y, s, t)
    w = vector(x, y, u, v)
    z = vector(x, y, s, t)
    e = quotient(x, y, u, v)
    h = quotient(x, y, s, t)
    det = u*t - v*s
    eqn = x*x-y**3-D
    checks = {}

    def equal(name, lhs, rhs):
        if not isinstance(lhs, tuple):
            lhs, rhs = (lhs,), (rhs,)
        for i, j in zip(lhs, rhs, strict=True):
            assert sp.rem(sp.expand(i-j), eqn, x).expand() == 0, name
        checks[name] = "zero polynomial remainder"

    equal("basis_quarter_discriminant", b*b-a*c, D*det**2)
    equal("vector_norm", norm(w), y*a)
    equal("alpha_norm", norm((x, 1)), y**3)
    equal("integral_quotient_without_division", cube(w), mul((x, 1), e))
    equal("quotient_norm_with_signed_A", norm(e), a**3)
    equal("mixed_product_arbitrary_determinant", mul(conjugate(w), z), scale(y, (b, det)))
    equal("change_vector_arbitrary_determinant", mul(w, (b, det)), scale(a, z))
    equal("cubic_divisibility_arbitrary_determinant", mul(e, cube((b, det))), scale(a**3, h))
    p, q, H, K = sp.symbols("p q H K")
    equal("box_coefficients", mul((H, K), cube((b, 1))),
          (H*(b**3+246*b)+82*K*(3*b*b+82), H*(3*b*b+82)+K*(b**3+246*b)))
    f = lambda m, n: m**3+3*m*n*n-18*n**3
    equal("positive_weight", mul(PLUS, cube((p, q)))[1], f(p+9*q, q))
    equal("inverse_weight", mul(INVERSE, cube((p, q)))[1], f(p-9*q, -q))
    return checks


def reduced_box():
    shapes, before, after, survivors = {}, {}, {}, []
    for a in range(-9, 10):
        if a == 0:
            continue
        for b in range(-4, 5):
            if 2*abs(b) > abs(a) or (b*b-D) % a:
                continue
            shapes.setdefault(a, []).append(b)
            for h, k in itertools.product(range(-61, 62), range(-6, 7)):
                if abs(norm((h, k))) != abs(a**3):
                    continue
                before[a] = before.get(a, 0) + 1
                dividend = mul((h, k), cube((b, 1)))
                if dividend[1] % (a**3) == 0:
                    after[a] = after.get(a, 0) + 1
                    assert dividend[0] % (a**3) == 0
                    survivors.append((a, b, h, k))
    assert set(map(abs, shapes)) == {1, 2, 3, 6, 9}
    assert {abs(a) for a in after} == {1}
    assert {(a,b) for a,b,_,_ in survivors} == {(1,0), (-1,0)}
    assert {a for a in before if abs(a) > 1} == {-9, 9}
    assert all((h*h-D*k*k) % 8 not in {27 % 8,-27 % 8} for h,k in itertools.product(range(8),repeat=2))
    assert all(h*h % 41 not in {216 % 41, -216 % 41} for h in range(41))
    return {"admissible_signed_A_to_centered_B": shapes,
            "counts_after_absolute_norm_by_A": before,
            "counts_after_signed_A_cubed_divides_imaginary_part": after,
            "surviving_tuples": survivors}


def signed_witnesses():
    orientation_counts = {-1: 0, 1: 0}
    reduced = []
    for x in (-9, 9):
        y = -1
        assert x*x - y**3 == D
        for u,v,s,t in itertools.product(range(-3,4), repeat=4):
            d = u*t-v*s
            if abs(d) != 1:
                continue
            b = mixed(x,y,u,v,s,t)
            a = form(x,y,u,v)
            w, z = vector(x,y,u,v), vector(x,y,s,t)
            e, h = quotient(x,y,u,v), quotient(x,y,s,t)
            assert cube(w) == mul((x,1), e)
            assert norm(e) == a**3
            assert mul(conjugate(w), z) == scale(y, (b, d))
            assert mul(e, cube((b,d))) == scale(a**3,h)
            orientation_counts[d] += 1
        for u,v,s,t in ((1,0,x,1),(0,1,-1,x)):
            assert u*t-v*s == 1
            a,b = form(x,y,u,v), mixed(x,y,u,v,s,t)
            e,h = quotient(x,y,u,v), quotient(x,y,s,t)
            assert abs(a)==1 and b==0 and abs(norm(e))==1
            assert mul(e, cube((b,1))) == scale(a**3,h)
            for unit in (PLUS,CONJUGATE):
                assert mul(mul(e,unit), cube((b,1))) == scale(a**3, mul(h,unit))
            reduced.append({"x":x,"y":y,"basis":[u,v,s,t],"A":a,"B":b,"E":e,"T":h})
        assert mul(PLUS if x==9 else INVERSE, cube(ONE)) == (x,1)
    return {"counts_by_determinant":orientation_counts,"reduced_bases":reduced}


def descent():
    assert mul(PLUS,INVERSE) == ONE
    assert norm(PLUS) == norm(INVERSE) == norm(CONJUGATE) == -1
    # If |k| >= 7 then 18*k² >= 882 > 729. Thus |h²-82k²| <= 729
    # implies 8|k| < |h| < 10|k|. For |N|=1 the same proof starts at |k|=1.
    assert (D-8**2)*7**2 > 729 and (10**2-D)*7**2 > 729
    assert D-8**2 > 1 and 10**2-D > 1
    broad_cases = 0
    for k in range(7,1001):
        for h in range(isqrt(D*k*k-729), isqrt(D*k*k+729)+1):
            if abs(h*h-D*k*k) > 729:
                continue
            for a,b in itertools.product((-h,h),(-k,k)):
                g=(a,b)
                smaller=min((mul(g,eps) for eps in (PLUS,CONJUGATE)),key=lambda z: abs(z[1]))
                assert abs(smaller[1]) < abs(b) and norm(smaller) == -norm(g)
                broad_cases += 1
    tested, max_length = 0,0
    for unit in (PLUS,INVERSE):
        power=ONE
        for n in range(1,101):
            power=mul(power,unit)
            for sign in (-1,1):
                z=scale(sign,power)
                orig=z
                exponent=0
                steps=0
                while z[1]:
                    smaller,move=min(((mul(z,PLUS),1),(mul(z,INVERSE),-1)),key=lambda p: abs(p[0][1]))
                    assert abs(smaller[1]) < abs(z[1]) and abs(norm(smaller)) == 1
                    z=smaller
                    exponent-=move
                    steps+=1
                assert abs(z[0]) == 1
                # Signed cube residue (+1 or -1) modulo powers of the norm-minus-one unit.
                residue = (exponent+1)%3-1
                cube_exp=(exponent-residue)//3
                root=z
                for _ in range(abs(cube_exp)):
                    root=mul(root,PLUS if cube_exp>0 else INVERSE)
                factor={0:ONE,1:PLUS,-1:INVERSE}[residue]
                assert mul(cube(root),factor) == orig
                tested+=1
                max_length=max(max_length,steps)
    return {"signed_small_norm_strict_decreases_for_7_to_1000":broad_cases,
            "signed_positive_and_negative_unit_powers_checked":tested,"max_descent_length":max_length}


if __name__ == "__main__":
    sha=hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    assert sha==EXPECTED
    print(json.dumps({"source_sha256":sha,"symbolic":bridge_symbols(),"finite_box":reduced_box(),
                      "signed_integral_witnesses":signed_witnesses(),"descent":descent()}, indent=2))
