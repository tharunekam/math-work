"""Independently replay all exact divisibility / Fermat composite witnesses."""
import argparse
import json
import re
from pathlib import Path


def encoded_factorization(n):
    result = []
    p = 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result.extend([p, e])
        p += 1
    if n > 1:
        result.extend([n, 1])
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    divisors = fermat = 0
    seen = set()
    lines = args.input.read_text().splitlines()
    for line in lines[:-1]:
        row = re.fullmatch(r"COMPOSITE F=(\d+) C=(\d+) L=(\d+) divisor=(\d+) fermat_base=(\d+)", line)
        assert row, line
        f, c, digits, divisor, base = map(int, row.groups())
        assert (f, digits) not in seen
        seen.add((f, digits))
        factors = encoded_factorization(f)
        assert int("".join(map(str, factors))) == c
        pow10 = 10**digits
        q, rem = divmod(10*c*pow10 + 1, f-10)
        assert rem == 0 and pow10//10 <= q < pow10 and q > factors[-2]
        assert f*q == 10*c*pow10+10*q+1
        if divisor:
            assert base == 0 and 1 < divisor < q and q % divisor == 0
            divisors += 1
        else:
            assert 1 < base < q and pow(base, q-1, q) != 1
            fermat += 1
    summary = dict(s.split("=") for s in lines[-1].split())
    assert int(summary["ordered"]) == len(seen) and int(summary["probable_primes"]) == 0
    print(json.dumps({"divisor_certificates": divisors, "fermat_certificates": fermat,
                      "verified_candidates": len(seen), "maximum_prefix": int(summary["max_prefix"]),
                      "maximum_terminal_prime_digits": int(summary["max_digits"])}, sort_keys=True))


if __name__ == "__main__":
    main()
