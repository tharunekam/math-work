"""Run Simon's two-descent on one cubic-field auxiliary curve for W14."""
import json
import sys
from sage.all import EllipticCurve, NumberField, PolynomialRing, QQ, ZZ, proof, set_random_seed, version


def main():
    h = ZZ(sys.argv[1])
    if h not in (57, 868):
        raise ValueError("expected 57 or 868")
    proof.all(True)
    set_random_seed(20261207)
    polynomial_ring = PolynomialRing(QQ, "t")
    t = polynomial_ring.gen()
    field = NumberField(t**3 - 16889935468, "a")
    a = field.gen()
    coefficient = -h * a**2 * (a - h)**3
    curve = EllipticCurve(field, [0, coefficient])
    point = curve(a * (a - h), a * (a - h)**2)
    N = ZZ(912056515272)
    beta = 108 * a**2
    k = QQ(12 * N) / (6 * h)
    delta = k - beta
    scale = beta / h
    assert -(beta * k**2 * delta**3) == scale**6 * coefficient
    assert k * delta == scale**2 * point[0]
    assert k * delta**2 == scale**3 * point[1]
    assert point[0] / (a * (a - h)) == 1
    metadata = {
        "sage": version(), "h": int(h), "m": int(6*h),
        "field": str(field.defining_polynomial()), "a6": str(coefficient),
        "point": [str(z) for z in point], "rank_lower_from_known_nontorsion": 1,
        "algorithm": "simon_two_descent", "limbigprime": 0, "seed": 20261207
    }
    print("W14_MODEL " + json.dumps(metadata, sort_keys=True), flush=True)
    lower, upper, points = curve.simon_two_descent(verbose=1, known_points=[point], limbigprime=0)
    if int(upper) < max(1, int(lower)):
        raise ArithmeticError("upper bound conflicts with independently verified nontorsion")
    result = dict(metadata, returned_lower=int(lower), returned_upper=int(upper),
                  returned_points=[[str(c) for c in curve(p)] for p in points],
                  meets_rank_condition=int(upper) < 3, subgroup_index_certified=False)
    print("W14_RANK_RESULT " + json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
