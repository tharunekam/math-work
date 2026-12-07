"""Rebuild the three-by-three two-spacing MGF and check its mixed cumulant."""
from fractions import Fraction
from math import factorial

import sympy as s


x, y = s.symbols("x y")
m = 3
b1, b2 = s.Rational(1, m), s.Rational(2, m)
c1, c2 = 1 - b1, 1 - b2
rate1, rate2 = c1, 2 * c2


def integrated_tail(rate, death, argument):
    return 1 / (rate + death - argument)


def two_integrated_tails(rate, death, a, b):
    return (integrated_tail(rate, death, a) + integrated_tail(rate, death, b)) / (
        rate + 2 * death - a - b
    )


fy = integrated_tail(rate1, c1, y)
mx_prefix = 1 + x * b2 * integrated_tail(rate2, c2, x)
mx_into_final = x * b1 * rate2 * integrated_tail(rate2, c2, x)
mgf = mx_prefix * (1 + y * b1 * fy) + mx_into_final * (
    integrated_tail(rate1, c1, x) + y * b1 * two_integrated_tails(rate1, c1, x, y)
)
assert mgf.subs({x: 0, y: 0}) == 1
g = s.factor(s.diff(mgf, y).subs(y, 0) / mgf.subs(y, 0))
expected = (9*x**3 - 51*x**2 + 98*x - 72) / (12*(x - 2)*(3*x**2 - 11*x + 12))
assert s.cancel(g - expected) == 0

# Independent rational coefficient calculation from the Chebyshev recurrence.
u_prev, u_curr = Fraction(0), Fraction(1)
for order in range(1, 16):
    u_prev, u_curr = u_curr, Fraction(11, 6) * u_curr - u_prev
coef = (1 + u_prev - u_curr) / (6 * 2**15)
assert coef == Fraction(-8192372573, 92442129447518208)
assert factorial(15) * coef == Fraction(-7175494327376375, 61917364224)
print("d/dy log M(x,0) =", g)
print("coefficient [x^15] =", coef)
print("joint cumulant =", factorial(15) * coef)
