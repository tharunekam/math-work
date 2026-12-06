"""Verify the displayed generic sections and poles with b symbolic."""
import sympy as S
b, t = S.symbols("b t")
a, c = b-1, b*t*t+b-1
scale = a*b*c
roots = [-b*c, -a*c, -a*b]
coefficient_x = sum(roots[i]*roots[j] for i in range(3) for j in range(i))
two_x = S.factor((coefficient_x / (2*scale))**2 + sum(roots))


def translate(x, j):
    branch = roots[j]
    v, w = [e for i, e in enumerate(roots) if i != j]
    return S.factor((branch + (branch-v)*(branch-w)/(x-branch))/scale)


x = S.factor((t*t-1)/a)
assert S.factor(translate(0, 2)-x) == 0
assert S.factor((1+a*x)*(1+b*x)-(1+c*x)) == 0
assert S.factor(S.prod(-v for v in roots)-scale**2) == 0
# Each pair records a pole in the auxiliary variable s=t² and its numerator.
s = S.symbols("s")
c_zero = -(b-1)/b
pole_tests = [(translate(0,0),c_zero), (translate(0,1),c_zero),
              (two_x/scale,c_zero), (translate(two_x,0),-1),
              (translate(two_x,1),-(b-2)/b), (translate(two_x,2),1)]
for expression, place in pole_tests:
    numerator, denominator = S.cancel(expression).as_numer_denom()
    def even_polynomial_at(poly):
        terms = S.Poly(poly, t).terms()
        assert all(k % 2 == 0 for (k,), value in terms)
        return S.factor(sum(value*s**(k//2) for (k,), value in terms).subs(s,place))
    assert even_polynomial_at(denominator) == 0
    value = even_polynomial_at(numerator)
    # The possible finite roots in b are all below four.
    assert value != 0
    assert all(root.is_real and root < 4 for root in S.solve(S.fraction(value)[0], b))
print("Verified the polynomial list and all six excluded poles for b >= 4.")
