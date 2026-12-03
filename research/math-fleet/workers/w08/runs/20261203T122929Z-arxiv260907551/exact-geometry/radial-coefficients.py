"""Exact moment check in zero-point-infinite-order-rigidity.md."""
import sympy as sp

m, z = sp.symbols("m z")


def binomial_polynomial(n, k):
    return sp.prod(n - j for j in range(k)) / sp.factorial(k)


def dirichlet_solution(j):
    return (z ** (j % 2) - z ** (j + 2)) / ((j + 1) * (j + 2))


def midpoint_moment(expression):
    terms = sp.Poly(expression, z).terms()
    return sp.factor(sum(
        coefficient / ((degree + 1) * (degree + 2))
        for (degree,), coefficient in terms if degree % 2 == 0
    ))


for k in (0, 2, 4):
    a = midpoint_moment(sum(
        binomial_polynomial(m - 1, k - j) * z ** (k - j)
        * binomial_polynomial(m, j) * dirichlet_solution(j)
        for j in range(k + 1)
    ))
    d = 2 * midpoint_moment(sum(
        binomial_polynomial(m, k + 1 - j) * z ** (k + 1 - j)
        * binomial_polynomial(m, j) * sp.diff(dirichlet_solution(j), z)
        for j in range(k + 2)
    ))
    after_quartic = sp.factor(d + 2 * m * a / 5)
    print(f"degree {k}: A={a}, D={sp.factor(d)}, combined={after_quartic}")
    expected = {
        0: 0,
        2: -m * (m - 1) * (3 * m - 1) / 900,
        4: -m * (m - 1) * (m - 2) * (11 * m**2 - 21 * m + 6) / 25200,
    }[k]
    assert sp.simplify(after_quartic - expected) == 0

# Offset-ray angular tests, using m as the generic exponent called n in the proof.
for k in (0, 2):
    a = midpoint_moment(sum(
        binomial_polynomial(m, k - j) * z ** (k - j)
        * binomial_polynomial(m, j) * dirichlet_solution(j)
        for j in range(k + 1)
    ))
    d = 2 * midpoint_moment(sum(
        binomial_polynomial(m + 1, k + 1 - j) * z ** (k + 1 - j)
        * binomial_polynomial(m, j) * sp.diff(dirichlet_solution(j), z)
        for j in range(k + 2)
    ))
    coefficient = sp.factor(d - 2 * a)
    print(f"shifted degree {k}: J={coefficient}")
    expected = -(m + 7) / 12 if k == 0 else -m * (7*m**2 + 36*m - 35) / 360
    assert sp.simplify(coefficient - expected) == 0
    if k == 2:
        assert coefficient.subs(m, -7) == sp.Rational(49, 45)
