"""Check the exact sixth coefficient in the tilted tensor-eigenvector test."""
import sympy as sp

a = sp.symbols("a")
k = sp.Rational(3, 5)
first_numerator = (
    sp.cosh((k + 1) * a) / sp.cosh(a) - sp.cosh(a)**k
).series(a, 0, 9).removeO()
second_factor = (
    sp.log(sp.cosh(a)) - a * sp.tanh(a)
).series(a, 0, 9).removeO()
mixed_midpoint = (
    a * first_numerator / (k * (k + 1) * sp.sinh(k * a))
    + a * sp.coth(k * a) * second_factor
).series(a, 0, 8)
print(mixed_midpoint)
assert sp.expand(mixed_midpoint.removeO()) == -7 * a**6 / 22500
