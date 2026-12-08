"""Check the level-18 seed table, exact orders, and a simultaneous avoidance witness."""
import argparse
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def prime_verifier(certificates):
    verified = set()

    def verify(n):
        if n in verified:
            return
        assert n >= 2
        cert = certificates.get(str(n))
        if cert is None:
            assert n < 1000 and factor(n) == {n: 1}, n
        else:
            fs = cert["factors"]
            a = cert["generator"]
            assert all(1 < p < n and exponent > 0 for p, exponent in fs)
            assert len({p for p, _ in fs}) == len(fs)
            assert prod(p**exponent for p, exponent in fs) == n - 1
            assert gcd(a, n) == 1 and pow(a, n-1, n) == 1
            for p, _ in fs:
                verify(p)
                assert gcd(pow(a, (n-1)//p, n)-1, n) == 1
        verified.add(n)
    return verify


def first_returns(base, modulus, limit):
    """Find the first positive exponents hitting +1 and -1 in [1,limit]."""
    stride = isqrt(limit) + 1
    babies = {}
    residue = 1
    for exponent in range(1, stride + 1):
        residue = residue * base % modulus
        babies.setdefault(residue, exponent)
    inverse = pow(residue, -1, modulus)
    targets = [1, modulus - 1]
    answers = [None, None]
    for start in range(0, limit, stride):
        for i in range(2):
            baby = babies.get(targets[i])
            if answers[i] is None and baby is not None and start + baby <= limit:
                answers[i] = start + baby
            targets[i] = targets[i] * inverse % modulus
        if all(x is not None for x in answers):
            break
    return answers


def main(root):
    source = root / "lemmas/ExtendedSeed53.lean"
    input_file = root / "verification/erdos1052/level18-cross-seed/extended/certificates.json"
    data = json.loads(input_file.read_text())
    assert (data["base"], data["level"]) == (53, 18)
    listing = source.read_text().split("def seeds : List (Nat × Nat) := [", 1)[1].split("]", 1)[0]
    pairs = [(int(d), int(q)) for d, q in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", listing)]
    assert pairs == [(r["d"], r["paths"][0][0]) for r in data["rows"]]
    assert len(pairs) == len(set(pairs)) == 263
    verify_prime = prime_verifier(data["lucas"])
    transcript = []
    count = 0
    multiple = prod(d for d, _ in pairs)
    witness = 1 + 2 * multiple * 10**100
    assert witness > 10**100 and witness % 2 == 1
    for d, q in pairs:
        assert d > 1 and d % 2 == 1
        verify_prime(q)
        period = (1 << 19) * d
        full, half = pow(53, period, q), pow(53, period//2, q)
        assert full == 1 and half == q-1
        tests = [[p, pow(53, period//p, q)] for p in factor(period)]
        assert all(x != 1 for _, x in tests)
        count += len(tests)
        returns = first_returns(53, q, period)
        assert returns == [period, period//2]
        assert witness % d == 1 and pow(53, witness << 18, q) != q-1
        transcript.append([d,q,period,full,half,tests,returns])
    digest = lambda b:hashlib.sha256(b).hexdigest()
    print(json.dumps(dict(rows=len(pairs), base=53, dyadic_level=18,
          modulus_primality="recursive Lucas criterion and trial division below 1000",
          prime_divisor_nonidentity_tests=count, independent_first_return_pairs=len(pairs),
          simultaneous_avoidance="For every B>=0, 1+2*B*product(d) is odd and 1 mod every d>1; all 263 primes miss. Independently evaluated for B=10^100.",
          input_sha256={str(p.relative_to(root)):digest(p.read_bytes()) for p in (source,input_file)},
          ordered_transcript_sha256=digest(json.dumps(transcript,separators=(',',':')).encode()),
          tool="CPython exact integers", result="pass"),indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    main(parser.parse_args().root.resolve())
