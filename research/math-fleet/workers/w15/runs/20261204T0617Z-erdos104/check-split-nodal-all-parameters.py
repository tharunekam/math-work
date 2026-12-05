"""Two rational grids exclude every positive parameter in the split nodal stress locus.

Run with Python 3 and SymPy. All matrix and polynomial constructions are exact over Q.
Only the wordwise gcd test uses a finite field, followed by a degree-preserving lift.
"""
from functools import reduce
from math import gcd, isqrt

import sympy as sym

X = sym.Symbol('X')
ONE = sym.Poly(1, X, domain=sym.QQ)
T = sym.Poly(X, X, domain=sym.QQ)
CELLS = [(i, j) for i in range(5) for j in range(5) if 2 <= i + j <= 6]
PRIME = 1_000_000_007


def verify_coordinate_transform():
    c, t, e1, e2 = sym.symbols('c t e1 e2')
    x, v = c**2, c**3
    u, w = c*(x+t), 1-c**4*t
    par = (1/v-v)/2
    raw = sym.Matrix([4*u**2*w, 2*u*(u**2-w**2), u**2*w-w**3+par*u*(u**2+w**2)])
    g = sym.Matrix([[sym.expand(a).coeff(t, i) for i in (0, 1, 2)] for a in raw])
    assert (raw - g*sym.Matrix([1-t**3, t, t**2])).applyfunc(sym.factor).is_zero_matrix
    assert sym.factor(g.det()+8*c**3*(1+x**3)**5) == 0
    length = 2*c*(1+x**3)*(x+t)*(1+x*t**2)
    assert sym.factor(length-2*u*(u**2+w**2)) == 0
    assert sym.factor(length**2-raw[0]**2-raw[1]**2) == 0
    U = -4*x*(x**3+1)-e2*x**2*(x**3-1)+e1*(x**3-1)
    V = 1-x**6+e2*x*(3*x**3-1)+e1*x**2*(x**3-3)
    denom = 1+x*e2+x**2*e1+x**3
    cof = g.cofactor_matrix()*sym.Matrix([1, -e2, e1])
    expected = 2*(1+x**3)**2*sym.Matrix([c*U, V, 4*c**3*denom])
    assert (cof-expected).applyfunc(sym.factor).is_zero_matrix
    print('Normalization, signed length and three homogeneous coordinate identities passed.')


def primitive_sample(a, b, ratio):
    a, b, ratio = map(sym.Rational, (a, b, ratio))
    labels = [a*ratio**i for i in range(5)] + [b*ratio**i for i in range(5)]
    labels.extend(1/(a*b*ratio**k) for k in range(2, 7))
    assert len(set(labels)) == 15 and all(t > 0 for t in labels)
    jacobian_transpose = sym.zeros(45, 19)
    terms = []
    for edge, (i, j) in enumerate(CELLS):
        ids = [i, 5+j, 8+i+j]
        a1, b1, d1 = [labels[k] for k in ids]
        assert a1*b1*d1 == 1
        e1, e2 = a1+b1+d1, a1*b1+b1*d1+d1*a1
        center = sym.Matrix([1, -e2, e1])
        beta = [b1*d1*(d1-b1), d1*a1*(a1-d1), a1*b1*(b1-a1)]
        raw = [sym.Matrix([1-q**3, q, q**2]) for q in (a1, b1, d1)]
        for pos, (k, coeff) in enumerate(zip(ids, beta)):
            assert raw[(pos+1)%3].cross(raw[(pos+2)%3]) == coeff*center
            jacobian_transpose[3*k:3*k+3, edge] = coeff*center
        C = T**3
        U = -4*T*(C+ONE)-e2*T**2*(C-ONE)+e1*(C-ONE)
        V = ONE-C**2+e2*T*(3*C-ONE)+e1*T**2*(C-3*ONE)
        W = T*U**2 + V**2
        for k, label in enumerate(labels):
            if k not in ids:
                W *= T+label
        terms.append((ids, beta, W))
    kernel = jacobian_transpose.nullspace()
    assert len(kernel) == 1 and kernel[0][CELLS.index((4,2))] != 0
    assert jacobian_transpose*kernel[0] == sym.zeros(45, 1)
    polys = []
    for k, label in enumerate(labels):
        total = 0*ONE
        for edge, (ids, beta, term) in enumerate(terms):
            if k in ids:
                total += kernel[0][edge]*beta[ids.index(k)]*term
        polys.append((T+label)*(ONE+label**2*T)*total)
    content = reduce(sym.gcd, polys).monic()
    assert content == T*(ONE+T**3)**4
    reduced = [poly.exquo(content) for poly in polys]
    degree = max(poly.degree() for poly in reduced)
    assert degree == 12
    den = sym.ilcm(*(int(q.q) for poly in reduced for q in poly.all_coeffs()))
    integers = [[int(den*poly.nth(i)) for i in range(degree+1)] for poly in reduced]
    divisor = gcd(*(n for row in integers for n in row))
    print(f'Grid ({a},{b},{ratio}): rank 18, omitted coefficient nonzero, '
          f'exact common content X*(1+X^3)^4, primitive degree {degree}.')
    return [[n//divisor for n in row] for row in integers]


def trim(coeffs):
    while coeffs and not coeffs[-1]:
        coeffs.pop()
    return coeffs


def finite_field_gcd(a, b):
    a, b = trim(a[:]), trim(b[:])
    while b:
        if len(b) == 1:
            return [1]
        inv = pow(b[-1], -1, PRIME)
        while len(a) >= len(b):
            shift, factor = len(a)-len(b), a[-1]*inv % PRIME
            for j, coeff in enumerate(b):
                a[shift+j] = (a[shift+j]-factor*coeff) % PRIME
            trim(a)
        a, b = b, a
    inv = pow(a[-1], -1, PRIME)
    return [(c*inv) % PRIME for c in a]


def verify_words(samples):
    assert all(PRIME % n for n in range(2, isqrt(PRIME)+1))
    rows = [[sum(v[i] for v in sample) for i in range(13)] for sample in samples]
    previous = 0
    visited = set()
    for index in range(1 << 14):
        mask = index ^ (index >> 1)
        assert mask not in visited
        visited.add(mask)
        if index:
            changed = mask ^ previous
            assert changed.bit_count() == 1
            bit = changed.bit_length()-1
            sign = 1-2*((mask >> bit) & 1)
            for row, sample in zip(rows, samples):
                for j, coeff in enumerate(sample[bit+1]):
                    row[j] += 2*sign*coeff
        previous = mask
        integral = [trim(row[:]) for row in rows]
        modular = [trim([v % PRIME for v in row]) for row in integral]
        assert integral[0] and len(integral[0]) == len(modular[0])
        h = finite_field_gcd(*modular)
        if mask == 0:
            assert h == [0, 0, 0, 1]
            assert all(row[:3] == [0, 0, 0] for row in integral)
        else:
            assert h == [1], (mask, h)
    assert len(visited) == 16384
    print('16384 sign words; first exact degree preserved modulo the prime in every case.')
    print('16383 coprime pairs; all-plus pair gcd X^3, including exact divisibility over Z.')
    print('No matched pair of signed numerators has a common positive real root.')


if __name__ == '__main__':
    verify_coordinate_transform()
    verify_words([primitive_sample(2, 3, 2), primitive_sample(5, 7, 3)])
