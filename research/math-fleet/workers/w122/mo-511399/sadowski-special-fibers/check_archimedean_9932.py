"""Independently verify the t=9932 intervals and six-dimensional lattices."""
import json
from fractions import Fraction
from pathlib import Path
from flint import acb, arb, ctx, fmpq, fmpz_mat

here = Path(__file__).resolve().parent
points = json.loads((here / "rank-five-certificate.json").read_text())["points"]
proof = json.loads((here / "archimedean-9932.json").read_text())
b, c = 119191, 1183924204
roots = [b*c, b, c]
ctx.prec = 4800

def rf(x):
    values = [x + e for e in roots]
    assert min(values) >= 0
    args = [arb(fmpq(v.numerator, v.denominator)) for v in values]
    val = acb.elliptic_rf(*args)
    assert val.imag.contains(0) and val.real > 0
    return val.real

period = 2 * rf(Fraction(-b))
assert period * 10**12 > 1
angles = []
for pair in points:
    x, y = map(Fraction, pair)
    a, d, e = roots
    assert y*y == (x+a)*(x+d)*(x+e)
    slope = (3*x*x + 2*sum(roots)*x + a*d + d*e + e*a)/(2*y)
    doubled = slope*slope - sum(roots) - 2*x
    angles.append(rf(doubled)/period)

for run in proof["runs"]:
    C = 10**run["scaleDigits"]
    H = 10**run["heightDigits"]
    w = list(map(int,run["weights"]))
    assert len(w) == 5
    for weight, angle in zip(w, angles):
        assert weight < C*angle and C*angle < weight+1
    basis = [[int(i == j) for j in range(5)]+[w[i]] for i in range(5)]
    basis.append([0,0,0,0,0,C])
    U = fmpz_mat([[int(x) for x in r] for r in run["matrix"]])
    assert abs(U.det()) == 1
    M = U*fmpz_mat(basis)
    G = M*M.transpose()
    previous = 1
    for size in range(1,7):
        leading = fmpz_mat([[G[i,j] for j in range(size)] for i in range(size)]).det()
        assert leading > 41*H*H*previous
        previous = leading
    print("Certified Carlson intervals and all six exact Gram bounds:", run["scaleDigits"], run["heightDigits"])
marks = json.loads((here/"pell-projection-9932-1000.json").read_text())
assert int(marks["bound"]) == 10**1000 and marks["status"] == "completed"
assert [x for x,_ in marks["marks"]] == [9932,18704,39729,189881,222743219182025507229956]
assert all(y*y == (x+1)*(b*x+1)*(c*x+1) for x,y in marks["marks"])
print("All five finite-projection inputs and their exact integer roots verified.")
