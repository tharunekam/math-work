"""Independent polynomial ODE recursion for the two frozen geodesic coefficients."""

import sympy as sp

a, r = sp.symbols("a r")


def inverse_second(rhs):
    primitive = sp.integrate(sp.integrate(rhs, r), r)
    left = primitive.subs(r, -1)
    right = primitive.subs(r, 1)
    return sp.expand(primitive - (left*(1-r) + right*(1+r))/2)


def midpoint_value(coeff):
    # Taylor coefficients of the scalar coordinate of the constant midpoint,
    # obtained by integrating tanh rather than the closed form for a mixed field.
    midpoint_ratio = sp.integrate(sp.series(sp.tanh(a), a, 0, 8).removeO(), a)/a
    return sp.series(sum(a**d*term.subs(r, midpoint_ratio)
                         for d, term in enumerate(coeff)), a, 0, 7).removeO().expand()


k = sp.Rational(3, 5)
j = [sp.Integer(0), r]
v = [sp.Integer(0), sp.Integer(0)]
w = [sp.Integer(0), sp.Integer(0)]
for degree in range(2, 7):
    j.append(inverse_second(k*sp.diff(j[degree-1], r)))
    v.append(inverse_second(-sp.diff(v[degree-1], r)-j[degree-2]))
    w.append(inverse_second(2*sp.diff(w[degree-1], r)-(r if degree == 3 else 0)))

tilted = midpoint_value(v)
untilted = 2*midpoint_value(w)
assert tilted == -7*a**6/22500
assert untilted == a**6/360
print("Independent ODE recurrence:", tilted, untilted)
