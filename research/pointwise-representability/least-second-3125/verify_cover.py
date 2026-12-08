"""Verify the base covering system and its prime certificates using standard Python.

Usage: python verify_cover.py covering-seeds.json prime-certificates.json small-offset-blockers.json
The lifted-order check proves the exceptional class for every choice of H,
including H larger than any exponent a finite search might inspect.
"""
import json
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
from sys import argv


def require(value, message):
    if not value:
        raise ValueError(message)


def prime_by_division(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def prime_factors_small(n):
    return [q for q in range(2, n + 1) if n % q == 0 and prime_by_division(q)]


class PrimeProofs:
    def __init__(self, certificate):
        self.nodes = certificate["nodes"]
        self.checked = set()
        require(certificate["trial_division_limit"] == 10_000, "unexpected trial division limit")

    def verify(self, n):
        if n in self.checked:
            return
        if n <= 10_000:
            require(prime_by_division(n), f"composite or non-prime leaf {n}")
        else:
            node = self.nodes[str(n)]
            g = node["base"]
            factors = [(int(p), k) for p, k in node["factors"]]
            require(1 < g < n, f"invalid witness at {n}")
            require(len({p for p, _ in factors}) == len(factors), f"repeated factor at {n}")
            require(all(2 <= p < n and isinstance(k, int) and k >= 1 for p, k in factors),
                    f"invalid factor at {n}")
            require(prod(p ** k for p, k in factors) == n - 1, f"incomplete factors at {n}")
            require(pow(g, n - 1, n) == 1, f"Fermat test failed at {n}")
            for p, _ in factors:
                self.verify(p)
                require(gcd(pow(g, (n - 1) // p, n) - 1, n) == 1,
                        f"Lucas order test failed for {n}, factor {p}")
            # For each prime divisor l of n, g has order n-1 modulo l.
            # Consequently n-1 divides l-1, which forces l=n.
        self.checked.add(n)


def verify_order(modulus, order, factors):
    require(pow(9, order, modulus) == 1, f"wrong period at modulus {modulus}")
    for p in factors:
        require(order % p == 0 and pow(9, order // p, modulus) != 1,
                f"nonminimal period at {modulus}, factor {p}")


def verify(data, certificate, small_offsets):
    s = data["s"]
    period = data["period"]
    target = data["r_target"] ** 2 + data["s_target"] ** 2
    require((s, data["r_target"], period) == (250, 1, 4725) and data["s_target"] in (625, 3125),
            "wrong target")
    proofs = PrimeProofs(certificate)
    covered = [0] * period
    seed_primes = set()
    stationary = set()
    for row in data["seeds"]:
        m, a, q = row["order"], row["residue"], int(row["prime"])
        require(1 <= m <= period and period % m == 0 and 0 <= a < m, "invalid congruence class")
        require(q not in seed_primes and q >= 7 and q % 4 == 3 and m != 7, f"invalid or duplicated seed {q}")
        seed_primes.add(q)
        proofs.verify(q)
        factors = prime_factors_small(m)
        verify_order(q, m, factors)
        square = q * q
        f = s * s + pow(9, a, square)
        require((f - target) % q != 0, f"prescribed positive offset incompatible at {q}")
        if pow(9, m, square) == 1:
            # n = f+q modulo q^2 gives exact valuation one for the whole class.
            verify_order(square, m, factors)
            require(gcd((f + q) - f, square) == q, "incorrect stationary shift")
            stationary.add(q)
        else:
            # Since the order modulo q^2 is m*q, for any H = a mod m,
            # n = s^2+9^H mod q^2 gives q^2|n-s^2-9^b iff b=H mod m*q
            # inside this row; all other b in the row have exact valuation one.
            verify_order(square, m * q, set(factors) | {q})
        for b in range(a, period, m):
            covered[b] += 1

    require(len(seed_primes) == 44 and stationary == {11}, "unexpected lifted orders")
    require(min(covered) > 0, "the period is not covered")
    # At 7 mod 8 the second root has at most one factor 2. This finite
    # blocker family covers first roots 1,2,3,6 outside the exceptional s=250 row.
    small_roots = set()
    for initial in (1, 2):
        v = initial
        while v < data["s_target"]:
            if v != s:
                small_roots.add(v)
            v *= 5
    expected_offsets = {u * u + v * v for u in (1, 2, 3, 6) for v in small_roots}
    require(len(small_offsets) == len(expected_offsets), "duplicate or missing small offset")
    require({f for f, q in small_offsets} == expected_offsets, "wrong small offset set")
    auxiliary = set()
    valuations = {}
    for v in sorted(small_roots):
        r = (31 - v * v) % 81
        h = 0
        while r and r % 3 == 0:
            h += 1
            r //= 3
        require(r and h in (1, 3), f"unexpected 3-adic valuation for {v}")
        valuations[str(v)] = h
    require((7 - target) % 8 == 5 and (31 - target) % 3 == 2,
            "positive witnesses fail at 2 or 3")
    for f, q in small_offsets:
        require(q not in seed_primes and q not in auxiliary and q % 12 == 11, f"bad blocker {q}")
        auxiliary.add(q)
        proofs.verify(q)
        require(pow(3, (q-1)//2, q) == 1, "small blocker could appear in a successor chain")
        require((f - target) % q != 0, f"positive offset collision at blocker {q}")
        require(gcd((f + q) - f, q * q) == q, "wrong small offset shift")
    require({str(n) for n in proofs.checked if n > 10_000} == set(proofs.nodes),
            "unused Lucas node")
    return {
        "period": period, "residues_covered": len(covered),
        "cover_multiplicities": dict(sorted(Counter(covered).items())),
        "seed_primes": len(seed_primes), "largest_seed": str(max(seed_primes)),
        "lucas_nodes": len(proofs.nodes), "stationary_seeds": sorted(stationary),
        "lifted_seed_orders_equal_mq": len(seed_primes - stationary),
        "small_offsets": len(auxiliary), "largest_small_blocker": max(auxiliary),
        "positive_offset": target, "small_second_root_3adic_valuations": valuations,
    }


if __name__ == "__main__":
    if len(argv) != 4:
        raise SystemExit(__doc__)
    inputs = [json.loads(Path(p).read_text()) for p in argv[1:]]
    print(json.dumps(verify(*inputs), indent=2))
