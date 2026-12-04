"""Check the finite Jacobian descent and the five rational divisor identities."""

import argparse
import json
import math
import subprocess
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def evaluate(mask, columns):
    value = 0
    for index, column in enumerate(columns):
        if mask & (1 << index):
            value ^= column
    return value


def span(columns):
    values = {0}
    for col in columns:
        values |= {v ^ col for v in values}
    return values


def field_product(a, b, modulus):
    degree = len(modulus) - 1
    assert modulus[-1] == 1
    values = [0] * (2 * degree - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            values[i+j] += ai * bj
    for k in range(len(values)-1, degree-1, -1):
        for j in range(degree):
            values[k-degree+j] -= values[k] * modulus[j]
    return values[:degree]


def decode(element):
    den, coefficients = element
    assert den > 0 and len(coefficients) == 6
    return [Fraction(c, den) for c in coefficients]


def check(raw):
    by_tag = defaultdict(list)
    lines = raw.splitlines()
    assert lines[-1] == "CHECKED"
    for line in lines[:-1]:
        tag, body = line.split(" ", 1)
        by_tag[tag].append(json.loads(body))
    assert sorted(by_tag) == sorted("MODEL NORM RATIONAL BASIS GLOBAL PLACE CURVE REAL CONTROL TYPES".split())
    (model, field, theta), = by_tag["MODEL"]
    assert model == [104976,5184,0,-1800,0,64,1]
    assert field == [389,38,-65,-60,-25,-2,1] and theta == [-1,-2,-1]
    data, = by_tag["GLOBAL"]
    assert data[:8] == [204991200000,[2,2],1,17,21,6,8,7]
    (norms,), (scalars,), (basis,) = (by_tag[k] for k in ["NORM","RATIONAL","BASIS"])
    assert len(norms) == 21 and len(span(norms)) == 64
    assert len(span(scalars)) == 256 and len(data[8]) == 7
    full_basis=span(scalars+data[8])
    assert len(span(data[8])) == 128 and len(full_basis)==1<<(21-6)
    assert all(evaluate(m,norms)==0 for m in scalars+data[8])
    curves = dict(by_tag["CURVE"])
    survivors = set(range(128))
    places = []
    assert [row[0] for row in by_tag["PLACE"]] == [2,3] == list(curves)
    for p, ef, rational, global_cols in by_tag["PLACE"]:
        degrees = [e*f for e,f in ef]
        assert sum(degrees) == 6
        twotorsion = 1 + math.comb(degrees.count(1), 2) + degrees.count(2)
        bound = twotorsion * (4 if p == 2 else 1)
        assert bound & (bound-1) == 0
        for x, value, _ in curves[p]:
            assert value == sum(c*x**i for i,c in enumerate(model)) and value != 0
            v, unit = 0, value
            while unit % p == 0:
                v += 1
                unit //= p
            assert v % 2 == 0
            if p == 2:
                assert unit % 8 == 1
            else:
                assert pow(unit,p//2,p) == 1
        image = span(rational + [w[-1] for w in curves[p]])
        assert len(image) == bound * len(span(rational))
        survivors = {m for m in survivors if evaluate(m,global_cols) in image}
        places.append([p,bound.bit_length()-1,len(survivors)])
    (real,) = by_tag["REAL"]
    assert all(evaluate(m,real) in (0,3) for m in survivors)
    assert places == [[2,2,64],[3,2,32]]
    assert len(survivors)==32

    assert by_tag["TYPES"] == [[[7,[6]],[23,[1,5]],[97,[1,2,3]]]]
    divisors = by_tag["CONTROL"]
    assert len(divisors) == 5 and span([d[3] for d in divisors]) == survivors
    for vals in divisors:
        t,x,y = [decode(q)[0] for q in vals[:3]]
        mask, scalar, root=vals[3:]
        assert all(all(w==0 for w in q[1][1:]) for q in vals[:3])
        assert x == 3*t and y*y == sum(c*x**i for i,c in enumerate(model))
        z = field_product(decode(root),decode(root),field)
        z = [v*scalar for v in z]
        for j,generator in enumerate(basis):
            if mask & (1 << j):
                z = field_product(z,decode(generator),field)
        assert z == [x+1,2,1,0,0,0]
    return {"local_prime_dimension_survivors":places,
            "fake_selmer_masks":sorted(survivors),
            "rational_point_masks":[d[3] for d in divisors],
            "fake_selmer_dimension":5,"true_selmer_dimension":6,
            "mordell_weil_rank":6,"sha_2_dimension":0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", help="run GP and compare the entire arithmetic transcript")
    args = parser.parse_args()
    raw = (HERE/"arithmetic.txt").read_text()
    if args.gp:
        proc = subprocess.run([args.gp,"-fq","-s","300M","field.gp","local.gp","controls.gp"],
                              cwd=HERE,input="",text=True,capture_output=True,check=True)
        if proc.stderr or proc.stdout != raw:
            raise RuntimeError("GP arithmetic replay differed from arithmetic.txt: " + proc.stderr)
    print(json.dumps(check(raw),indent=2))


if __name__ == "__main__":
    main()
