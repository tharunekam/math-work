"""Independently check certified square inputs with FLINT/Arb and exact Gram determinants."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from flint import acb, arb, ctx, fmpq, fmpz_mat

HERE = Path(__file__).resolve().parent


def angles_and_period(model, points):
    a, b, c = map(int, model)
    assert 0 < a < b < c
    roots = [a*b, a*c, b*c]

    def integral(x):
        values = [x + e for e in roots]
        assert min(values) >= 0
        args = [arb(fmpq(v.numerator, v.denominator)) for v in values]
        val = acb.elliptic_rf(*args)
        assert val.imag.contains(0) and val.real > 0
        return val.real

    period = 2 * integral(Fraction(-roots[0]))
    angles = []
    for pair in points:
        x, y = map(Fraction, pair)
        h, j, k = roots
        assert y*y == (x+h)*(x+j)*(x+k)
        slope = (3*x*x + 2*sum(roots)*x + h*j + j*k + k*h)/(2*y)
        doubled = slope*slope - sum(roots) - 2*x
        angles.append(integral(doubled)/period)
    return angles, period


def verify_lattice(run, angles):
    rank = len(angles)
    scale = 10**run["scaleDigits"]
    height = 10**run["heightDigits"]
    weights = list(map(int,run["weights"]))
    assert len(weights) == rank
    for weight, angle in zip(weights, angles):
        assert weight < scale*angle and scale*angle < weight+1
    basis = [[int(i == j) for j in range(rank)]+[weights[i]] for i in range(rank)]
    basis.append([0]*rank + [scale])
    transform = fmpz_mat([[int(x) for x in row] for row in run["matrix"]])
    assert abs(transform.det()) == 1
    reduced = transform * fmpz_mat(basis)
    gram = reduced * reduced.transpose()
    previous = 1
    minimum = (rank+(rank+1)**2)*height*height
    for size in range(1,rank+2):
        block = fmpz_mat([[gram[i,j] for j in range(size)] for i in range(size)])
        determinant = block.det()
        assert determinant > minimum*previous
        previous = determinant


def verify_model(t, coefficients, points, runs, period_exponent):
    ctx.prec = 4*(max(row["scaleDigits"] for row in runs)+100)
    angles, period = angles_and_period(coefficients, points)
    assert period * 10**period_exponent > 1
    for run in runs:
        verify_lattice(run, angles)
    ledger = json.loads((HERE/f"pell-projection-{t}-1000.json").read_text())
    assert int(ledger["bound"]) == 10**1000 and ledger["status"] == "completed"
    a,b,c = map(int, coefficients)
    assert ledger["abc"] == [a,b,c]
    assert len(ledger["marks"]) == len(set(x for x,y in ledger["marks"])) == 5
    assert all(0 < x <= 10**1000 and y*y == (a*x+1)*(b*x+1)*(c*x+1)
               for x,y in ledger["marks"])
    print(f"Verified all {len(angles)} real logarithms, both lattices and five square roots at t={t}.")
    return [x for x,y in ledger["marks"]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    rank_five = json.loads((HERE/"rank-five-certificate.json").read_text())
    proof = json.loads((HERE/"archimedean-9932.json").read_text())
    hits = verify_model(9932,[1,119191,1183924204],rank_five["points"],proof["runs"],12)
    assert hits == [9932,18704,39729,189881,222743219182025507229956]
    if args.all:
        for row in json.loads((HERE/"archimedean-rank-three.json").read_text()):
            hits = verify_model(row["parameter"],row["coefficients"],row["points"],row["runs"],20)
            t = int(row["parameter"])
            from math import isqrt
            s = isqrt(33*t*t+46*t+17)
            assert s*s == 33*t*t+46*t+17
            assert sorted(hits) == sorted([t,(21*t+13-3*s)//2,4*t+1,(21*t+13+3*s)//2,
                                           (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)])
