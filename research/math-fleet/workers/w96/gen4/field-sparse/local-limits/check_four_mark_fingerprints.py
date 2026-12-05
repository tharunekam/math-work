"""Replay the four-mark stability certificate on the original H10 and H15 packets."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


# Baseline prime, rotation, optimum, block width, number of certified rows,
# original packet sha256.
CASES = {
    "H10": (1039, 440450, 991, 209, 209,
            "832fd9e44b15898788c8d04000a713ca61f97bc3fc66fbeef98c45757fb25aed"),
    "H15": (33287, 561517773, 32527, 128, 7480,
            "2820827e4b091f880ec9cfbd64791cc1f53ac7c591780bd41df99107536a47c8"),
}


def primes_through(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((limit - d*d)//d + 1)
    return [i for i in range(2, limit + 1) if prime[i]]


def remove_support(n, support):
    while (factor := gcd(n, support)) > 1:
        n //= factor
    return n


def prime_factors(n):
    factors = set()
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            factors.add(d)
        while n % d == 0:
            n //= d
    if n > 1:
        factors.add(n)
    return factors


def block_cap(forms, baseline, cutoff):
    # Anchor the earliest surviving row. Every later row supplies a pair
    # determinant divisible by the same competing characteristic. Retain a
    # branch whenever its gcd could still have a prime divisor above cutoff.
    def additional(values, start, common):
        best = 0
        for i in range(start, len(values)):
            refined = gcd(common, values[i])
            if refined > cutoff:
                best = max(best, 1 + additional(values, i + 1, refined))
        return best

    cap = 1
    for i, (a, b) in enumerate(forms):
        values = []
        for c, d in forms[i + 1:]:
            det = abs(a*d - b*c)
            assert det != 0 and det % baseline == 0
            while det % baseline == 0:
                det //= baseline
            values.append(det)
        cap = max(cap, 1 + additional(values, 0, 0))
    return cap


def verify(path, rows, tag):
    baseline, rotation, optimum, width, expected_rows, digest = CASES[tag]
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    xs = json.loads(data)["marks"]
    assert xs == sorted(set(xs)) and len(rows) == expected_rows
    cutoff = len(xs) - len(rows)
    support = prod(primes_through(cutoff)) * baseline
    seen = set()
    forms = []
    possible_rank_divisors = set()
    for row in rows:
        assert len(row) == len(set(row)) == 4 and not seen.intersection(row)
        assert all(0 <= i < len(xs) for i in row)
        seen.update(row)
        x, z, y, w = (xs[i] for i in row)
        gap = x - z
        assert gap > 0 and w - y == 2*gap
        a, b = gap + 2*(y - z), (2*z + gap)*y - 2*z*z
        # Raw slope: the baseline descent happens before normalization.
        assert a % baseline and (a*rotation + b) % baseline == 0
        # Check three exact evaluations of the reduced cubic identity.
        for t in (0, 1, -2):
            assert (x+t)**2*(y+t) - (z+t)**2*(w+t) == gap*(a*t+b)
        divisor = gcd(a, b)
        assert remove_support(divisor, support) == 1
        forms.append((a//divisor, b//divisor))
        possible_rank_divisors.update(prime_factors(gcd(gap, abs(y-z), abs(w-z))))

    largest_class = max(max(Counter(x % q for x in xs).values())
                        for q in possible_rank_divisors)
    assert largest_class < cutoff and 2*cutoff > baseline-1
    caps = [block_cap(forms[i:i+width], baseline, cutoff)
            for i in range(0, len(forms), width)]
    bound = cutoff + sum(caps)
    assert (bound, largest_class) == {"H10": (820, 521), "H15": (25466, 16406)}[tag]
    return {"input_sha256": digest, "marks": len(xs), "rows": len(rows),
            "distinct_certificate_marks": len(seen), "block_size": width,
            "block_cap_histogram": dict(Counter(caps)), "cutoff": cutoff,
            "largest_possible_single_residue_class": largest_class,
            "largest_rank_prime_checked": max(possible_rank_divisors),
            "residue_primes_checked": len(possible_rank_divisors),
            "competing_graph_score_upper": bound, "baseline_score": optimum,
            "replacement_radius": (optimum-bound-1)//2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("H10", "H15", "certificate"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    certificate = json.loads(args.certificate.read_text())
    assert set(certificate) == set(CASES)
    result = {tag: verify(getattr(args, tag), certificate[tag], tag) for tag in CASES}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
