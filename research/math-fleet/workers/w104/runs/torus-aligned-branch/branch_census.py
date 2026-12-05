"""Check finite nonzero branch values of the two binary derivative polynomials."""

import argparse
import csv
import json
from collections import Counter
from pathlib import Path


def remainder(a, modulus):
    while a and a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def multiply_mod(a, b, modulus):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return product


def compose_mod(outer, inner, modulus):
    inner = remainder(inner, modulus)
    result = 0
    for i in range(outer.bit_length() - 1, -1, -1):
        result = multiply_mod(result, inner, modulus) ^ ((outer >> i) & 1)
    return remainder(result, modulus)


def derivative(f):
    return sum(1 << (i - 1) for i in range(1, f.bit_length(), 2) if (f >> i) & 1)


def strip_zero_factor(f):
    assert f
    return f >> ((f & -f).bit_length() - 1)


def algebra_minpoly(value, modulus):
    """First linear dependence of 1,value,... in the binary quotient algebra."""
    if modulus == 1:
        return 1
    degree = modulus.bit_length() - 1
    value = remainder(value, modulus)
    power = 1
    basis = {}
    for exponent in range(degree + 1):
        vector, coefficients = power, 1 << exponent
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector, coefficients
                break
            previous, relation = basis[pivot]
            vector ^= previous
            coefficients ^= relation
        else:
            assert compose_mod(coefficients, value, modulus) == 0
            return coefficients
        power = multiply_mod(power, value, modulus)
    raise AssertionError("no linear dependence")


def nonzero_branch_polynomial(f):
    critical = derivative(f)
    assert critical
    # All uses here have f(0)=0 whenever 0 is critical.
    if critical % 2 == 0:
        assert f % 2 == 0
    critical = strip_zero_factor(critical)
    return strip_zero_factor(algebra_minpoly(f, critical))


def derivative_polynomials(limit):
    # P_0=0, P_1=1; x and x+1 obey v^2+v+Z=0.
    polys = [0, 1]
    for n in range(2, limit + 1):
        polys.append(polys[n - 1] ^ (polys[n - 2] << 1))
    return polys


def exceptional(limit):
    powers = [1 << i for i in range(1, limit.bit_length() + 1)]
    return {p + 1 for p in powers} | {p * p - p + 1 for p in powers}


def census(max_d, max_u):
    polys = derivative_polynomials(max(max_d, max_u))
    exceptions = exceptional(max_d)
    rows = []
    for d in range(3, max_d + 1, 2):
        if d in exceptions:
            continue
        ground = nonzero_branch_polynomial(polys[d])
        degree = (d - 1) // 2
        for u in range(3, min(d, max_u) + 1, 2):
            g = polys[u] << ((d - u) // 2)
            dg = derivative(g)
            s = dg.bit_length() - 1
            assert g.bit_length() - 1 == degree and dg
            common = gcd(ground, nonzero_branch_polynomial(g))
            # Separate input-side check for the absence of a common branch value.
            critical = strip_zero_factor(dg)
            via_input = gcd(critical, compose_mod(ground, g, critical))
            assert (common == 1) == (via_input == 1)
            rows.append((d, u, degree, s, hex(common), int(2*s >= degree and common == 1)))
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-d", type=int, default=255)
    parser.add_argument("--max-u", type=int, default=63)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    rows = census(args.max_d, args.max_u)
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "pairs.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["D", "u", "M", "deg_G_prime", "common_nonzero_branch_polynomial", "certified"])
        writer.writerows(rows)
    by_u = Counter(row[1] for row in rows if row[-1])
    counts = {
        "ground_limit": args.max_d,
        "torus_limit": args.max_u,
        "tested": len(rows),
        "certified": sum(by_u.values()),
        "by_positive_torus_residue": dict(sorted(by_u.items())),
        "meaning": "Each certified pair covers both torus signs and all rotations over sufficiently large fields."
    }
    data = json.dumps(counts, indent=2) + "\n"
    (args.out / "summary.json").write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
