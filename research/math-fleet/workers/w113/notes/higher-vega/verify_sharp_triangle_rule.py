"""Exact polynomial certificate for the three higher-Vega triangle policies.

Variables in a monomial are (k, a, d, v). No floating-point computations.
"""
from fractions import Fraction as F
import json


class Polynomial(dict):
    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((key, F(x)) for key, x in value.items() if x)
        else:
            super().__init__({(0, 0, 0, 0): F(value)} if value else {})

    def __add__(self, value):
        out = self.copy()
        for key, x in Polynomial(value).items():
            out[key] = out.get(key, 0) + x
        return Polynomial(out)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -x for key, x in self.items()})

    def __sub__(self, value):
        return self + (-Polynomial(value))

    def __rsub__(self, value):
        return Polynomial(value) - self

    def __mul__(self, value):
        out = {}
        for key, x in self.items():
            for other, y in Polynomial(value).items():
                term = tuple(a+b for a, b in zip(key, other))
                out[term] = out.get(term, 0) + x*y
        return Polynomial(out)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (1/F(scalar))


def variable(index):
    return Polynomial({tuple(int(j == index) for j in range(4)): 1})


k, a, d, v = (variable(j) for j in range(4))
i = 3+k


def controls(b):
    core = (3*i-1)*a + (9*i-7)*d
    total = core + 8*b + (18*i-12)*d
    width, high, low, pole = a+3*d, b+(3*i-2)*d, b+(3*i-3)*d, b+d
    fill = ((i-1)*a+(9*i-7)*d)/2
    matching = high*(fill+2*b)
    interval = pole*pole+2*low*pole+fill*fill/2+(width/2-2*d)*fill+width*width/8
    parity = width*width*i*i/8-(i-1)*width*d+high*core/2
    return total, (matching, interval, parity)


def margin(name, b):
    total, upper = controls(b)
    index = {"matching": 0, "interval": 1, "parity": 2}[name]
    return 65*total*total - 3364*upper[index]


def rows(poly, has_v):
    terms = [(2,0,0), (1,1,0), (0,2,0)]
    if has_v:
        terms += [(1,0,1), (0,1,1), (0,0,2)]
    result = [[poly.get((j,*m), F(0)) for j in range(3)] for m in terms]
    assert all(x.denominator == 1 for row in result for x in row)
    exact = Polynomial({(j,*m): x for m,row in zip(terms,result) for j,x in enumerate(row)})
    assert poly == exact
    return [[int(x) for x in row] for row in result]


def main():
    switch = (3*i-1)*a/6+(3*i-2)*d/12
    original = {}
    for name, arm, b in [
        ("matching_zero", "matching", 0), ("matching_switch", "matching", switch),
        ("interval_zero", "interval", 0), ("interval_switch", "interval", switch),
        ("parity_above_switch", "parity", switch+v)
    ]:
        poly = 288*margin(arm,b)
        original[name] = rows(poly,arm == "parity")
        if arm == "parity":
            poly -= (157808+14616*k*k)*(a-d)*(a-d)
        table = rows(poly,arm == "parity")
        assert min(x for row in table for x in row) >= 0
        assert table[0][0] > 0 and table[2][0] > 0
        if arm == "parity":
            assert table[5][0] > 0
    curvature = {}
    for arm in ("matching", "interval"):
        poly = margin(arm, v)
        curvature[arm] = int(-poly[(0,0,0,2)])
        assert curvature[arm] > 0
        assert switch*poly == ((switch-v)*margin(arm,0) + v*margin(arm,switch)
                                + curvature[arm]*switch*v*(switch-v))
    # A literal matching policy has b=b0-1, a=0, d=1, for every integer i>=5.
    # Expand its normalized cost directly at arbitrary i and recover the limit.
    new_i = k
    b = (3*new_i-14)/12
    mass = (9*new_i-7)+8*b+(18*new_i-12)
    cost = (b+3*new_i-2)*(4*b+9*new_i-7)/2
    assert 3*mass == 87*new_i-85
    assert 72*cost == (39*new_i-38)*(30*new_i-35)
    obj = cost[(2,0,0,0)]/(mass*mass)[(2,0,0,0)]
    assert obj == F(65,3364)
    radius = 2*(F(1,50)-obj)
    assert radius == F(57,42050)
    print(json.dumps(dict(strict_cost_upper=str(obj), total_variation_radius=str(radius),
        original_control_commit="8a74b742acf2c11a0ff2294ed67d936783d83d46",
        table_scaling="288*(65*T^2-3364*U)", coefficient_order=["a^2","a*d","d^2","a*v","d*v","v^2"],
        coefficients=original, parity_square=[157808,0,14616],
        concavity_correction=curvature,
        limiting_matching_cost="(39*i-38)*(30*i-35)/(8*(87*i-85)^2)",
        sharpness_scope="the specified three-way selection rule"), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
