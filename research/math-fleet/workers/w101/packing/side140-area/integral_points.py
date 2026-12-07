"""Enumerate integral points of the exact side-140 complementary area curve."""
import json
from sage.all import EllipticCurve, ZZ, proof
from sage.version import version

proof.all(True)
curve = EllipticCurve([0, 0, 0, -9, -1587600])
print("SageMath", version, "curve", curve, flush=True)
print("Curve discriminant", curve.discriminant(), flush=True)
basis = curve.gens(proof=True)
assert curve.gens_certain()
print("Proven Mordell-Weil basis", basis, flush=True)
print("Torsion order", curve.torsion_order(), flush=True)
points = curve.integral_points(mw_base=basis, both_signs=True, verbose=True)
coordinates = []
for p in points:
    x, y = ZZ(p[0]), ZZ(p[1])
    assert y*y == x**3 - 9*x - 1587600
    coordinates.append([int(x), int(y)])
prefixes = []
for x, y in coordinates:
    if x % 3 == 0 and y % 9 == 0 and x >= 147 and y > 0:
        n, side = x // 3 - 1, y // 9
        assert n*(n+1)*(n+2) == 3*(side*side+19600)
        prefixes.append([n, side])
prefixes.sort()
assert all(p in prefixes for p in [[48, 140], [624, 9020], [29400, 2910600]])
print("CERTIFIED_BASIS_ENUMERATION", json.dumps({
    "integral_points": sorted(coordinates),
    "area_compatible_prefixes": prefixes,
    "has_proved_generators": bool(curve.gens_certain())
}), flush=True)
