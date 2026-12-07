"""Reconstruct the least nonnegative CRT multiplier certified by the deep-cell packets."""
import argparse
from hashlib import sha256
from math import gcd
from pathlib import Path
from runpy import run_path


def join(value, modulus, residue, new_modulus):
    correction = (residue - value) * pow(modulus, -1, new_modulus) % new_modulus
    return value + modulus * correction


def solve_ray(ray):
    u = v = 0
    modulus = 1
    for _, n, a, b, c in ray:
        if gcd(a, n) == 1:
            x, y = c * pow(a, -1, n) % n, 0
        else:
            assert gcd(b, n) == 1
            x, y = 0, c * pow(b, -1, n) % n
        u = join(u, modulus, x, n)
        v = join(v, modulus, y, n)
        modulus *= n
    assert all((a * u + b * v - c) % n == 0 for _, n, a, b, c in ray)
    return u, v


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true", help="also print the exact decimal multiplier and modulus")
    options = cli.parse_args()
    checker = Path(__file__).with_name("stripe_720_deep19.py")
    checked = run_path(str(checker))
    baseline = checked["z"]
    k, l, B, C, D = baseline["source"]
    m, modulus = int(baseline["seed"]), int(baseline["modulus"])
    factors = []
    for packet, _, _ in checked["packets"]:
        phases, _ = checked["decoded"](packet.name)
        factors.extend(p for p, _, _ in phases)
    assert len(factors) == len(checked["used"]) > 0
    for p, ray in zip(factors, checked["rays"][-len(factors):], strict=True):
        u, v = solve_ray(ray)
        x, y = k + B * u + C * v, l + D * v
        term = pow(2, x, p) * pow(3, y, p) % p
        m = join(m, modulus, -pow(term, -1, p), p)
        modulus *= p
        assert (m * term + 1) % p == 0
    assert 0 <= m < modulus and m > max(factors)
    assert m % int(baseline["modulus"]) == int(baseline["seed"])
    for label, value in [("multiplier", m), ("modulus", modulus)]:
        decimal = str(value)
        print(label, len(decimal), "decimal digits; SHA256", sha256(decimal.encode("ascii")).hexdigest())
        if options.full:
            print(decimal)


if __name__ == "__main__":
    main()
