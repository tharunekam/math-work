"""Evaluate two independent Lucas character algorithms for missing fixed-C profiles."""
from __future__ import annotations
import argparse
import hashlib
import json
import math
from pathlib import Path
try:
    from gmpy2 import mpz
    ENGINE = "gmpy2"
except ImportError:
    mpz = int
    ENGINE = "python-bigint"


def read(path):
    return json.loads(path.read_bytes())


def common_exponent(n, pool):
    marks = (2, 13313, 39937, 1238926361552897,
             93461639715357977769163558199606896584051237541638188580280321, 10321)
    e = n ** 63 * math.prod(map(int, pool))
    for prime in marks:
        power = 1
        while power * prime <= n + 1:
            power *= prime
        e *= power
    return e


def lucas_scalar(t, bits, n):
    a, b = mpz(2), t
    for digit in bits:
        ab = (a * b - t) % n
        if digit == "0":
            a, b = (a * a - 2) % n, ab
        else:
            a, b = ab, (b * b - 2) % n
    return a


def quadratic_trace(t, bits, n):
    a, b = mpz(0), mpz(1)
    for digit in bits:
        square_a = a * a % n
        c = (t * square_a + 2 * a * b) % n
        d = (b * b - square_a) % n
        if digit == "1":
            a, b = (t * c + d) % n, -c
        else:
            a, b = c, d
    return (t * a + 2 * b) % n


def evaluate(n, q, bits):
    d = int(q)
    assert d % 4 == 3 and math.gcd(4 - d, n) == 1
    t = mpz(2 * (4 + d) * pow(4 - d, -1, int(n)) % n)
    v = lucas_scalar(t, bits, n)
    assert v == quadratic_trace(t, bits, n)
    return dict(prime=q, source="fresh", evaluatedExponentBits=len(bits),
                trace=str(t), residue=str(v), gcd=str(math.gcd(n, v - 2)))


def self_test():
    for modulus in (11, 35, 91):
        n = mpz(modulus)
        for t in (3, 6, 9):
            prev, nxt = 2, t
            for k in range(33):
                assert lucas_scalar(mpz(t), bin(k)[2:], n) == prev
                assert quadratic_trace(mpz(t), bin(k)[2:], n) == prev
                prev, nxt = nxt, (t * nxt - prev) % modulus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("shard", type=int, choices=range(9))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    plan = read(args.base / "trace-plan.json")
    n = mpz((2 ** 3328 + 1) // ((2 ** 256 + 1) * 13313 * 39937))
    assert str(n) == plan["C"] and len(plan["pool"]) == len(set(plan["pool"])) == 462
    assert len(plan["fresh"]) == len(set(plan["fresh"])) == 150
    bits = bin(common_exponent(n, plan["pool"]))[2:]
    assert len(bits) == plan["fullExponentBits"] == 227945
    self_test()
    # The control verifies this independent implementation against an immutable JS result.
    first_control = read(args.base / "traces" / "fresh-000.json")[0]
    assert evaluate(n, plan["fresh"][0], bits) == first_control
    remaining = list(range(24, 75)) + list(range(93, 150))
    indices = remaining[12 * args.shard:12 * (args.shard + 1)]
    assert len(indices) == 12
    args.output.mkdir(parents=True, exist_ok=True)
    for i in indices:
        row = evaluate(n, plan["fresh"][i], bits)
        package = dict(index=i, row=row)
        output = args.output / ("fresh-%03d.json" % i)
        output.write_text(json.dumps(package, indent=2) + "\n")
        print("OMA_FRESH_CHARACTER " + json.dumps(package, separators=(",", ":")), flush=True)
    print("OMA_FRESH_SHARD " + json.dumps(dict(engine=ENGINE, shard=args.shard, indices=indices,
          plan_sha256=hashlib.sha256((args.base / "trace-plan.json").read_bytes()).hexdigest(),
          files={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(args.output.glob("*.json"))})),flush=True)


if __name__ == "__main__":
    main()
