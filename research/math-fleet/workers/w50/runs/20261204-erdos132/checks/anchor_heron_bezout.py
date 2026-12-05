"""Construct and check rational polynomial Bezout certificates for anchor areas."""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def plus(a, b):
    result = [Fraction(0)] * max(len(a), len(b))
    for i, c in enumerate(a):
        result[i] += c
    for i, c in enumerate(b):
        result[i] += c
    return trim(result)


def scale(a, c):
    return trim([x*c for x in a])


def minus(a, b):
    return plus(a, scale(b, -1))


def times(a, b):
    result = [Fraction(0)] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return trim(result)


def divrem(a, b):
    if not b:
        raise ZeroDivisionError("zero polynomial")
    result = []
    rest = list(a)
    while len(rest) >= len(b):
        term = [Fraction(0)] * (len(rest)-len(b)) + [rest[-1]/b[-1]]
        result = plus(result, term)
        rest = minus(rest, times(term, b))
    return result, rest


def inverse(h, mod):
    a, b = h, mod
    x0, x1 = [Fraction(1)], []
    y0, y1 = [], [Fraction(1)]
    while b:
        q, r = divrem(a, b)
        a, b = b, r
        x0, x1 = x1, minus(x0, times(q, x1))
        y0, y1 = y1, minus(y0, times(q, y1))
    if len(a) != 1:
        raise ValueError("area shares a nonconstant factor with the defining polynomial")
    x, y = scale(x0, 1/a[0]), scale(y0, 1/a[0])
    if plus(times(h, x), times(mod, y)) != [Fraction(1)]:
        raise ValueError("Bezout identity failed")
    return x, y


def polynomial(x):
    return trim([Fraction(a) for a in (x if isinstance(x, list) else [x])])


def produce(terms):
    output = []
    for f, sides in terms:
        mod = polynomial(f or [0, 1])
        r, s, t = map(polynomial, sides)
        cross = plus(plus(times(r,s), times(r,t)), times(s,t))
        squares = plus(plus(times(r,r), times(s,s)), times(t,t))
        h = minus(scale(cross, 2), squares)
        inv, corr = inverse(h, mod)
        output.append([[str(c) for c in p] for p in (mod, r, s, t, inv, corr)])
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    rows = produce(json.loads(args.terms.read_text()))
    args.target.write_text(json.dumps(rows, separators=(",", ":"))+"\n")
    print(f"Verified {len(rows)} polynomial Bezout identities")
