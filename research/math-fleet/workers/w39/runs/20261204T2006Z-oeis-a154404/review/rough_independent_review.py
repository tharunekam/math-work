"""Independent exact review of the fixed-modulus rough-residual certificates.

The proof is the weighted union bound: for a fixed n, each screening prime
can intercept only one residue bucket. No optimizer or probabilistic
primality test is involved in this verification.
"""

import argparse
import gzip
import hashlib
import json
from math import factorial, gcd
from pathlib import Path


def fib(n):
    if n == 0:
        return 0, 1
    a, b = fib(n // 2)
    c, d = a * (2 * b - a), a * a + b * b
    return (d, c + d) if n % 2 else (c, d)


def primes_through(n):
    flags = [False, False] + [True] * (n - 1)
    for p in range(2, n + 1):
        if flags[p]:
            for j in range(p * p, n + 1, p):
                flags[j] = False
    return [p for p, is_prime in enumerate(flags) if is_prime]


def review(coeff_path, index_path):
    raw = coeff_path.read_bytes()
    payload = gzip.decompress(raw) if coeff_path.suffix == ".gz" else raw
    certs = json.loads(payload)
    indices = json.loads(index_path.read_bytes())
    assert certs and indices
    modulus = certs[0]["modulus"]
    limit = certs[0]["prime_limit"]
    generation_threshold = certs[0]["nmin"]
    assert isinstance(modulus, int) and modulus >= 2
    assert {c["residue"] for c in certs} == set(range(modulus))
    assert len(certs) == modulus
    ps = primes_through(limit)
    index_map = {}
    for x, s, t in indices:
        assert all(type(v) is int for v in (x, s, t))
        assert x not in index_map and s >= 2 and t >= 1
        f = fib(s)[0]
        cat = factorial(2 * t) // (factorial(t) * factorial(t + 1))
        assert x == f + cat
        index_map[x] = (s, t)
    used = set()
    details = []
    for cert in sorted(certs, key=lambda c: c["residue"]):
        assert cert["modulus"] == modulus
        assert cert["prime_limit"] == limit
        assert cert["nmin"] == generation_threshold
        residue = cert["residue"]
        weights = cert["weights"]
        assert weights and len({x for x, _ in weights}) == len(weights)
        for x, w in weights:
            assert type(x) is int and type(w) is int and w > 0
            assert x in index_map and gcd(residue - x, modulus) == 1
            used.add(x)
        maxima = []
        for p in ps:
            if modulus % p == 0:
                # n = residue (mod modulus) ensures this p never intercepts.
                assert all((residue - x) % p != 0 for x, _ in weights)
                continue
            buckets = [0] * p
            for x, w in weights:
                buckets[x % p] += w
            maxima.append((p, max(buckets)))
        total = sum(w for _, w in weights)
        max_weight = max(w for _, w in weights)
        capacity = sum(m for _, m in maxima)
        margin = total - capacity
        # Strict inequality is exactly the integer certificate for >= 3.
        assert margin > 2 * max_weight
        guaranteed = (margin - 1) // max_weight + 1
        details.append({"residue": residue, "shifts": len(weights),
                        "total_weight": total, "screening_capacity": capacity,
                        "uncovered_weight_lower_bound": margin,
                        "largest_weight": max_weight,
                        "guaranteed_distinct_residuals": guaranteed,
                        "per_prime_maximum_weights": maxima})
    assert used == set(index_map)
    threshold = max(used) + 3
    assert threshold <= generation_threshold
    assert all(2 <= s <= threshold + 1 and 1 <= t <= threshold
               for s, t in index_map.values())
    return {"status": "independently_verified_integer_certificate",
            "lean_verified": False, "full_conjecture_proved": False,
            "prime_limit": limit, "all_screening_primes": ps,
            "threshold_n": str(threshold), "modulus": modulus,
            "residue_classes": len(details), "distinct_indexed_shifts": len(used),
            "minimum_distinct_rough_residuals": min(d["guaranteed_distinct_residuals"] for d in details),
            "coefficients_file_sha256": hashlib.sha256(raw).hexdigest(),
            "coefficients_uncompressed_sha256": hashlib.sha256(payload).hexdigest(),
            "indices_file_sha256": hashlib.sha256(index_path.read_bytes()).hexdigest(),
            "certificate_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "method": "Fast-doubling Fibonacci, factorial Catalan, sieve-derived prime list, complete index audit, independent integer residue-bucket capacities and weighted union inequality.",
            "classes": details}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", type=Path)
    parser.add_argument("indices", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = review(args.coefficients, args.indices)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "classes"}, indent=2))
