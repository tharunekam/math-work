"""Verify the two subfield screens and every six-solution full-field certificate."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd, lcm
from pathlib import Path
import json


def poly_mod(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length() - y.bit_length())
    return x


def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a


def prime_factors(n):
    primes = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        primes.append(n)
    return primes


class BinaryField:
    def __init__(self, poly):
        self.poly = poly
        self.n = poly.bit_length() - 1
        self.q = 1 << self.n
        self.order = self.q - 1
        assert self.pow(2, self.q) == 2
        for p in prime_factors(self.n):
            assert poly_gcd(self.pow(2, 1 << (self.n // p)) ^ 2, poly) == 1
        for p in prime_factors(self.order):
            assert self.pow(2, self.order // p) != 1
        assert self.pow(2, self.order) == 1

    def mul(self, a, b):
        # Carryless multiplication first, Euclidean polynomial remainder afterwards.
        product = 0
        while b:
            lowest = b & -b
            product ^= a << (lowest.bit_length() - 1)
            b -= lowest
        return poly_mod(product, self.poly)

    def pow(self, a, d):
        result = 1
        for digit in bin(d)[2:]:
            result = self.mul(result, result)
            if digit == "1":
                result = self.mul(result, a)
        return result

    def short_screen(self):
        exp = [1]
        for _ in range(1, self.order):
            exp.append(self.mul(exp[-1], 2))
        logs = {v: i for i, v in enumerate(exp)}
        assert len(logs) == self.order
        # One nonzero member per unordered pair, special pair {0,1} handled below.
        pairs = [(logs[x], logs[x ^ 1]) for x in range(2, self.q, 2)]
        out = []
        for d in range(1, self.order):
            if gcd(d, self.order) != 1:
                continue
            count = {1: 1}
            for a, b in pairs:
                image = exp[a * d % self.order] ^ exp[b * d % self.order]
                count[image] = count.get(image, 0) + 1
                if count[image] > 2:
                    break
            else:
                assert 2 in count.values()
                out.append(d)
        return out


def equivalence_class(d, modulus):
    result = set()
    for a in (d, pow(d, -1, modulus)):
        orbit = set()
        while a not in orbit:
            orbit.add(a)
            a = (2 * a) % modulus
        result |= orbit
    return result


def verify(path):
    lines = [l.split() for l in path.read_text().splitlines()]
    assert lines[0][:2] == ["dimension8", "polynomial"]
    assert lines[1][:2] == ["dimension12", "polynomial"]
    assert lines[3][:2] == ["dimension24", "polynomial"]
    fields = [BinaryField(int(lines[j][2])) for j in [0, 1, 3]]
    assert [f.n for f in fields] == [8, 12, 24]
    r8, r12 = (set(f.short_screen()) for f in fields[:2])
    assert len(r8) == int(lines[0][-1]) and len(r12) == int(lines[1][-1])
    f = fields[2]
    period = lcm(fields[0].order, fields[1].order)
    # Independent CRT enumeration: scan one common period, then its lifts.
    residues = {e for e in range(period) if e % 255 in r8 and e % 4095 in r12}
    remaining = {d for e in residues for d in range(e, f.order, period) if gcd(d, f.order) == 1}
    total = len(remaining)
    by_min = {}
    while remaining:
        group = equivalence_class(min(remaining), f.order)
        assert group <= remaining
        by_min[min(group)] = group
        remaining -= group
    assert [total, len(by_min)] == [int(lines[2][4]), int(lines[2][-1])]
    observed = set()
    survivors = []
    expected_inverse_histogram = [f.q//2+1, f.q//2-2, 1]
    assert int(lines[4][2]) == f.order - 1
    assert list(map(int, lines[4][-3:])) == expected_inverse_histogram
    for tag, *args in lines[5:-1]:
        rep, size, *values = map(int, args)
        assert rep in by_min and rep not in observed and len(by_min[rep]) == size
        observed.add(rep)
        if tag == "FAIL":
            value, *xs = values
            six = {v for x in xs for v in (x, x ^ 1)}
            assert len(six) == 6
            assert all((f.pow(x, rep) ^ f.pow(x^1, rep)) == value for x in six)
        else:
            assert tag == "PASS" and f.order-1 in by_min[rep]
            assert values == expected_inverse_histogram
            survivors.append(rep)
    if lines[-1][-1] == "all-residual":
        assert observed == set(by_min)
    else:
        assert lines[-1][-1] == "structured"
        assert observed == {key for key, ds in by_min.items() if any(
            min(d.bit_count(), (f.order-d).bit_count()) <= 4 or
            any(d % ((1<<k)-1) == 1 for k in (6, 8, 12)) for d in ds)}
    assert [len(observed),len(survivors)] == [int(lines[-1][2]),int(lines[-1][5])]
    return {"mode":lines[-1][-1],"subfield_residues":{"8":len(r8),"12":len(r12)},
            "lifts":total,"inverse_frobenius_classes":len(by_min),"fully_tested_classes":len(observed),
            "six_point_certificates":len(observed)-len(survivors),"survivors":survivors,
            "inverse_fibers_0_2_4":expected_inverse_histogram}


if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("log", type=Path)
    args=parser.parse_args()
    print(json.dumps(verify(args.log), indent=2))
