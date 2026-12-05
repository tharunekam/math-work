#!/usr/bin/env python3
"""Replay exceptional-trace and boundary-inertia refinements to the W91 character sieve."""

import argparse
from fractions import Fraction
from hashlib import sha256
from json import dumps
from pathlib import Path

from character_sieve import factor_set, parameters, prime_factor_table, summary

BASELINE_SHA256 = "4847ee0b8cef96419601cf4a94abec3484955389de3070900813daabcdd4bda7"
TRACE_QUARTIC = (2, -12, -5, -2, 1)


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def divmod_poly(a, b, p):
    rem = trim(a)
    quo = [0] * max(0, len(rem) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while len(rem) >= len(b):
        j = len(rem) - len(b)
        c = quo[j] = rem[-1] * inv % p
        for i, coeff in enumerate(b):
            rem[j + i] = (rem[j + i] - c * coeff) % p
        rem = trim(rem)
    return trim(quo), rem


def gcd_poly(a, b, p):
    while b:
        a, b = b, divmod_poly(a, b, p)[1]
    return [(c * pow(a[-1], -1, p)) % p for c in a] if a else []


def mulmod(a, b, modulus, p):
    if not a or not b:
        return []
    prod = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            prod[i + j] += x * y
    return divmod_poly([v % p for v in prod], modulus, p)[1]


def xpower(exponent, modulus, p):
    v, t = [1], [0, 1]
    while exponent:
        if exponent % 2:
            v = mulmod(v, t, modulus, p)
        t = mulmod(t, t, modulus, p)
        exponent //= 2
    return v


def trace_loss(p, k):
    if p == 2 or k >= 5:
        return 0
    h = [c % p for c in TRACE_QUARTIC]
    for t in {0, 2 % p, 5 % p}:
        while True:
            quotient, rem = divmod_poly(h, [(-t) % p, 1], p)
            if rem:
                break
            h = quotient
    if len(h) <= 1:
        return 0

    def degree_sum(j):
        polynomial = xpower(p**j, h, p)
        polynomial += [0] * max(0, 2 - len(polynomial))
        polynomial[1] = (polynomial[1] - 1) % p
        squarefree = gcd_poly(h, trim(polynomial), p)
        residual, total = h, 0
        while len(squarefree) > 1:
            total += len(squarefree) - 1
            residual, rem = divmod_poly(residual, squarefree, p)
            assert not rem
            squarefree = gcd_poly(squarefree, residual, p)
        return total

    total = degree_sum(k)
    if k in (2, 3):
        total -= degree_sum(1)
    elif k == 4:
        total -= degree_sum(2)
    assert 0 <= total <= 4
    return 2 * total


def passes(q, ps, data, k, genus, b, loss, inertia, exact_boundary=False):
    e, theta_num, D, v, s = data
    if v <= 0:
        return False
    mass = (1 << k) * ((s - 1) * D + 2 * v)
    plus, cubic = 0, 0
    if inertia:
        prefix_count = sum((q + 1) % p == 0 for p in ps[:k])
        base = 1 << prefix_count
        plus = v * (base - 1)
        plus += base * sum(D - D // p for p in ps[k:] if (q + 1) % p == 0)
        if q % 3 == 2:
            cubic = v if 3 in ps[:k] else 2 * D // 3
    assert 0 <= cubic <= plus <= mass - v
    left = theta_num * (v * (q + 1 - b) - b * plus) - loss * e * D
    if exact_boundary:
        assert inertia
        def at_direction(order):
            product = Fraction(1)
            tail = Fraction(v, D)
            for index, p0 in enumerate(ps):
                if (q + 1) % p0:
                    continue
                ramanujan = p0 - 1 if (q + 1) % (order * p0) == 0 else -1
                if index < k:
                    product *= 1 - Fraction(ramanujan, p0 - 1)
                else:
                    tail -= Fraction(ramanujan, p0)
            return product * tail
        beta = at_direction(1 if q % 2 == 0 else 2)
        if b == 3:
            beta += 2 * at_direction(3)
        left = theta_num * (v * (q + 1) - D * beta) - loss * e * D
    right = theta_num * ((2 * genus + 3) * mass - 3 * v - 3 * plus - 2 * cubic)
    assert right >= 0
    return left > 0 and left * left > q * right * right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="sorted loss-16 residual rows from character_sieve.py")
    parser.add_argument("--emit", type=Path, help="write sorted residual rows for all refinements combined")
    args = parser.parse_args()
    raw = args.baseline.read_bytes()
    if sha256(raw).hexdigest() != BASELINE_SHA256:
        parser.error("the supplied residual rows do not match the signed baseline replay")
    old = [tuple(map(int, line.split())) for line in raw.splitlines()]
    spf = prime_factor_table(max(q for q, _ in old) + 1)
    remaining = {mode: [] for mode in ("sharp_loss", "trace_degrees", "boundary", "boundary_sharp", "combined", "signed", "genus", "signed_genus")}
    for q, a in old:
        p = spf[q]
        assert p**a == q
        ps = sorted(factor_set(q - 1, spf) | factor_set(q + 1, spf))
        pars = [parameters(ps, k) for k in range(len(ps) + 1)]
        b = 3 if q % 3 == 2 else 1
        genus = 2 if p == 3 else 3
        basic = 0 if p == 2 or a >= 5 else 8
        loss = trace_loss(p, a)
        assert loss <= basic
        modes = {"sharp_loss": (basic, False), "trace_degrees": (loss, False),
                 "boundary": (16, True), "boundary_sharp": (basic, True), "combined": (loss, True)}
        for mode, (cap, inertia) in modes.items():
            if not any(passes(q, ps, v, k, genus, b, cap, inertia) for k, v in enumerate(pars)):
                remaining[mode].append((q, a))
        if remaining["combined"] and remaining["combined"][-1] == (q, a):
            gsharp = 1 if p == 43 else 2 if p in (2, 3, 5) else 3
            for mode, newg, signed in (("signed", genus, True), ("genus", gsharp, False),
                                       ("signed_genus", gsharp, True)):
                if not any(passes(q, ps, v, k, newg, b, loss, True, signed) for k, v in enumerate(pars)):
                    remaining[mode].append((q, a))
    stats = {}
    for mode, rows in remaining.items():
        stats[mode], output = summary(rows)
        if mode == "signed_genus" and args.emit:
            args.emit.write_bytes(output)
    assert set(remaining["combined"]) <= set(remaining["boundary_sharp"]) <= set(remaining["boundary"])
    assert set(remaining["combined"]) <= set(remaining["trace_degrees"]) <= set(remaining["sharp_loss"])
    print(dumps({"baseline_rows": len(old), "baseline_sha256": BASELINE_SHA256, "results": stats},
                sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
