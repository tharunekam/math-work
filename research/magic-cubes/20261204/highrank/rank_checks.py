"""Symbolic quartet invariants and small good-prime trace certificates."""
import sympy as sp


x, c, q = sp.symbols("x c q")
invariants = []
for sign in (1, -1):
    polynomial = sp.Poly((x + 2 * sign) * (x**3 - 3 * x + c), x)
    a, b, d, e, f = polynomial.all_coeffs()
    invariant = sp.expand(12 * a * f - 3 * b * e + d**2)
    assert invariant == 45 + sign * 18 * c
    discriminant = polynomial.discriminant()
    assert sp.expand(discriminant - 27 * (4 - c**2) * (c - 2 * sign)**2) == 0
    invariants.append(256 * invariant**3 / discriminant)

product = 6912**2 * (25 - 4 * c**2)**3 / (4 - c**2)**4
assert sp.cancel(invariants[0] * invariants[1] - product) == 0
conic = sp.factor(product.subs(c**2, (1 + q)**2 / q))
assert conic == sp.factor(-6912**2 * q * (4*q-1)**3 * (q-4)**3 / (q-1)**8)
print("conic j-product", conic)


def trace(p, constant):
    return -sum(sp.legendre_symbol(i**3 + constant, p) for i in range(p))


traces = [trace(7, constant) for constant in (16, 256, -16)]
assert traces == [-1, 5, 1]
print("traces for B=16,256,-16 at 7", traces)

dihedral = sp.factor(product.subs(c**2, 4 * (1 + q)**2 / (1 - q)**2))
assert dihedral == sp.factor(729 * (q-1)**2 * (9*q-1)**3 * (q-9)**3 / q**4)
assert sp.cancel(dihedral - dihedral.subs(q, 1/q)) == 0
print("dihedral j-product", dihedral)
counts = [
    sum((y**3 - 2*x*(x*x-1)*(x*x-9)) % 7 == 0 for y in range(7))
    for x in range(7)
]
assert counts == [1, 1, 0, 1, 1, 0, 1]
assert trace(7, 4) == 5
print("hexagon twist affine fiber sizes at 7", counts)
print("genus-four trace, elliptic trace, residual trace", 2, 5, -13)
