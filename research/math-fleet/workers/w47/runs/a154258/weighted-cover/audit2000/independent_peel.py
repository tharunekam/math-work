"""Check the B2000 lift certificate with fast doubling and cyclic convolutions."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt, lcm
from pathlib import Path


def fib_pair(index, prime):
    a, b = 0, 1
    for bit in bin(index)[2:]:
        c = a * (2 * b - a) % prime
        d = (a * a + b * b) % prime
        a, b = (c, d) if bit == "0" else (d, (c + d) % prime)
    return a, b


def period(prime):
    # Test an order bound first so a bad bound is caught independently.
    if prime == 5:
        upper = 20
    elif pow(5, (prime - 1) // 2, prime) == 1:
        upper = prime - 1
    else:
        upper = 2 * (prime + 1)
    assert fib_pair(upper, prime) == (0, 1)
    factors = {k for k in range(1, isqrt(upper) + 1) if upper % k == 0}
    divisors = sorted(factors | {upper // k for k in factors})
    return next(k for k in divisors if fib_pair(k, prime) == (0, 1))


def unique_coset_histograms(values, stride):
    return {tuple(sorted(Counter(values[a::stride]).items())) for a in range(stride)}


def convolution_peak(prime, linear, squares):
    best = 0
    for first in linear:
        for second in squares:
            # Equal histograms give identical cyclic convolutions. Multiplicities
            # within them must still be counted, including repeated square values.
            freq = {}
            for x, nx in first:
                for y, ny in second:
                    r = (x + y) % prime
                    freq[r] = freq.get(r, 0) + nx * ny
            best = max(best, max(freq.values()))
    return best


def verify(path):
    raw = path.read_bytes()
    packet = json.loads(raw)
    bound = packet["bound"]
    assert bound == 2000
    primes = [p for p in range(3, bound + 1, 2) if all(p % k for k in range(2, isqrt(p) + 1))]
    assert len(primes) == packet["primes"]
    periods = {p: period(p) for p in primes}
    remaining = set(primes)
    groups = []
    refined = []
    for number, group in enumerate(packet["groups"], start=1):
        terms = group["terms"]
        cut = {row[0] for row in terms}
        assert cut and len(cut) == len(terms) and cut <= remaining
        remaining -= cut
        stride = lcm(6, *(periods[p] for p in remaining))
        cost = Fraction()
        for p, g, d, supplied in terms:
            T = periods[p]
            assert (g, d) == (gcd(stride, T), T // gcd(stride, T))
            seq = [fib_pair(k, p)[0] for k in range(T)]
            linear = unique_coset_histograms(seq, g)
            coarse = d * max(mult for row in linear for _, mult in row)
            if coarse > supplied:
                squares = unique_coset_histograms([x * x % p for x in seq], g)
                peak = convolution_peak(p, linear, squares)
                assert peak <= supplied, (p, peak, supplied)
                refined.append(dict(prime=p, group=number, period=T, stride_gcd=g,
                                    orbit_size=d, peak=peak, cap=supplied))
            cost += Fraction(supplied, d * d)
        assert cost == Fraction(group["cost"]) and cost < 1
        groups.append({"group": number, "cost": str(cost)})
    assert remaining == set(packet["core"]) and sorted(remaining) == packet["core"]
    maximum = max(groups, key=lambda g: Fraction(g["cost"]))
    return {
        "input_sha256": hashlib.sha256(raw).hexdigest(),
        "bound": bound, "odd_primes": len(primes), "groups": len(groups),
        "removed": len(primes) - len(remaining), "core": sorted(remaining),
        "maximum_group_cost": maximum,
        "smallest_slack": str(1 - Fraction(maximum["cost"])),
        "exact_convolution_count": len(refined),
        "exact_peaks_equal_supplied": sum(r["peak"] == r["cap"] for r in refined),
        "refinements": refined,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    print(json.dumps(verify(parser.parse_args().certificate), indent=2))
