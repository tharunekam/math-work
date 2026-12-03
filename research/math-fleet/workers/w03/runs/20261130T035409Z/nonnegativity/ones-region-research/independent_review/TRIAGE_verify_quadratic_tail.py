#!/usr/bin/env python3
"""Independent, bounded exact checks; the universal proof is reviewed separately.

No author file is modified. No Lean, network, or coefficient-range scan is run.
The direct divisor evaluator deliberately does not use the author's J_p routine.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json

BASE = Path(__file__).resolve().parents[1]
EXPECTED = {
    "QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md": "4fd7efc3bb83dcf2b108943027a3f63c5fd93035817b886017562998deebcd97",
    "verify_targeted_identities.py": "1bc114d7350b32e673fc61c1e15a2ccf3d9f7a68c13eb857155b1da22990a268",
    "TARGETED_EXACT_RESULT.json": "8e6081a8bb145353b13a58533a04a8cef18a243c906d9278a476e3bee2f33266",
    "MANIFEST.json": "15572d094f1826d906427d7b4420e51c71b45175a5fa2d8df7497b63677b9110",
}


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    parity = 0
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            parity ^= 1
            if n % p == 0:
                return 0
        p += 1
    if n > 1:
        parity ^= 1
    return -1 if parity else 1


def ramanujan(d, k):
    return sum(a * mobius(d // a) for a in divisors(d) if k % a == 0)


def direct_moment(parts):
    # All requested patterns use only primes 2,3,5 and contain a one.
    # Nonsquarefree divisor terms vanish; unused primes cancel against S_n.
    assert len(parts) % 2 == 0 and 1 in parts
    assert all(all(p in (2, 3, 5) for p in divisors(k)
                   if p > 1 and len(divisors(p)) == 2) for k in parts)
    squarefree_modulus = 30
    normalization = F(3, 2) * F(4, 3) * F(6, 5)
    terms = [F(prod(ramanujan(d, k) for k in parts), d)
             for d in divisors(squarefree_modulus)]
    return sum(terms, F(0)) / normalization


def z(parts):
    return prod(k**count * factorial(count) for k, count in Counter(parts).items())


def main():
    hashes = {}
    for name, expected in EXPECTED.items():
        data = (BASE / name).read_bytes()
        actual = sha256(data).hexdigest()
        assert actual == expected, name
        hashes[name] = actual
    author_manifest = json.loads((BASE / "MANIFEST.json").read_text())
    for name, entry in author_manifest["files"].items():
        data = (BASE / name).read_bytes()
        assert len(data) == entry["bytes"]
        assert sha256(data).hexdigest() == entry["sha256"]
    for name, expected in author_manifest["input_sha256"].items():
        assert sha256((BASE.parent / name).read_bytes()).hexdigest() == expected

    original = (6, 6, 6, 5, 5)
    expected_children = {
        (2, 4, 5, 6, 6, 6): F(-5, 72),
        (3, 3, 5, 6, 6, 6): F(-29, 72),
        (2, 5, 5, 5, 6, 6): F(-413, 72),
        (3, 4, 5, 5, 6, 6): F(-35, 24),
    }
    actual_children = set()
    for k in set(original):
        for a in range(2, k):
            b = k + 1 - a
            if 2 <= a <= b:
                child = list(original)
                child.remove(k)
                child.extend((a, b))
                actual_children.add(tuple(sorted(child)))
    assert actual_children == set(expected_children)
    direct = {}
    for nonones, expected in {original: F(-35, 24), **expected_children,
        (6, 6, 5, 5, 2, 2, 4): F(49, 24)}.items():
        parts = tuple(nonones) + (1,) * (8 - len(nonones))
        assert sum(parts) == 31 and len(parts) == 8
        actual = direct_moment(parts)
        assert actual == expected
        direct[str(nonones)] = str(actual)

    rho = (6, 6, 5, 5, 2, 2, 4)
    assert z(original) == 64800 and z(rho) == 115200
    ratio = F(49, 24) / F(35, 24) * F(z(original), z(rho))
    assert ratio == F(63, 80)
    assert ratio * 3 * 2 == F(189, 40) > 1
    assert F(35, 24 * 64800) == F(7, 311040)
    pair_r8 = direct_moment(rho + (1,)) / z(rho + (1,))
    pair_r8 += direct_moment(original + (1,) * 3) / z(original + (1,) * 3)
    assert pair_r8 == F(7, 311040 * factorial(3)) * (F(189, 40) - 1) > 0

    # Boundary identities are not a finite-range proof of the theorem.
    assert direct_moment((1, 1)) / z((1, 1)) == F(1, 2)
    assert direct_moment((2, 1)) / z((2, 1)) == F(1, 6)
    assert F(3, 2)**3 / factorial(3) / (1 - F(3, 8)) == F(9, 10)
    assert [9, -9 + 16, 18 - 16] == [9, 7, 2]
    result = {
        "status": "PASS_BOUNDED_INDEPENDENT_IDENTITIES",
        "author_hashes_verified": hashes,
        "direct_divisor_moments": direct,
        "direct_divisor_definition": "sum_{d|30} prod_i sum_{a|gcd(d,k_i)} a*mu(d/a) / (d*(3/2)*(4/3)*(6/5))",
        "refinement_types_exhausted": len(actual_children),
        "pair_ratio_constant": str(ratio),
        "pair_r8": str(pair_r8),
        "geometric_tail_bound": "9/10",
        "range_scan": False,
        "universal_proof_by_test_claimed": False,
        "kernel_checked": False,
        "author_files_modified": False,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
