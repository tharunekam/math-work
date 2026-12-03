"""Check the proposed integer identity and the constants in the independent bounds."""

from fractions import Fraction

from sympy import expand, symbols

p, h, ell, r = symbols("p h ell r")
a = h * p - ell
defect = a * (p - 1) - ell * r
denominator = ell * (p**3 + p**2 + p + 1) + h
large_g = a * p**4 - denominator * r
e = h**2 - (p + 2) * ell * defect
right = (
    ell * defect * (3 * p + 1)
    + defect * h
    + h * ell * (2 * p - 1)
    - ell**2
    - ell * large_g
)
assert expand(e * p * (p - 1) - right) == 0

coefficient = Fraction(100, 99) ** 2 * 2 * Fraction(1, 2) ** 2
assert coefficient + Fraction(1, 3) < 1
upper_slack = p * (p - 1) - (p / 4 + Fraction(1, 20)) * (7 * p / 2 + 1)
assert expand(40 * upper_slack) == 5 * p**2 - 57 * p - 2
print("Exact E identity and both coefficient comparisons pass.")
