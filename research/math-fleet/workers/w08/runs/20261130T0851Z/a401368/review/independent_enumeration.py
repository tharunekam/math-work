#!/usr/bin/env python3
"""Independent sieve and additive-convolution check of exact A401368 H1.

No author-generator imports, Lean execution, or external prime library.
"""

import hashlib
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NMAX = 300
SUMMAX = 2 * NMAX
PRIMEMAX = SUMMAX + 4
PINNED = {
    "REDUCTION.lean": (
        "94e01d0befa2bef080b14def195590adca026dfb53cf61741dc971e989d7111f",
        "0d9621adf0f84ae72d91086216217e3cf0d8537c",
    ),
    "STATEMENT.lean": (
        "e8391563b07f4da1c5e818c504dc4cf7763c59e02b272f950ffb018106ed84bc",
        "73fcdaf3b712a3ff26076813124960f2dad2ca09",
    ),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def nat_sub(a, b):
    return a - b if a >= b else 0


def sieve(limit=PRIMEMAX):
    prime = [True] * (limit + 1)
    prime[0] = prime[1] = False
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for composite in range(p * p, limit + 1, p):
                prime[composite] = False
    return prime


def predicates(prime):
    twin = [prime[p] and (prime[nat_sub(p, 2)] or prime[p + 2])
            for p in range(SUMMAX + 1)]
    cousin = [prime[q] and (prime[nat_sub(q, 4)] or prime[q + 4])
              for q in range(SUMMAX + 1)]
    return twin, cousin


def valid(n, p, q, prime):
    return (type(p) is int and type(q) is int and 0 <= p <= SUMMAX
            and 0 <= q <= SUMMAX and p + q == 2 * n and prime[p]
            and (prime[nat_sub(p, 2)] or prime[p + 2]) and prime[q]
            and (prime[nat_sub(q, 4)] or prime[q + 4]))


def compute():
    sources = {}
    for name, (expected_sha, expected_blob) in PINNED.items():
        raw = (ROOT / "a401368_admission" / name).read_bytes()
        assert sha(raw) == expected_sha and blob(raw) == expected_blob
        sources[name] = {"sha256": sha(raw), "git_blob": blob(raw), "bytes": len(raw)}

    prime = sieve()
    twin, cousin = predicates(prime)
    twin_values = [p for p, ok in enumerate(twin) if ok]
    cousin_values = [q for q, ok in enumerate(cousin) if ok]
    # Multiplying the two distinct indicator polynomials counts role-labelled
    # pairs.  There is no p<=q filter, and no division by a symmetry factor.
    counts = [0] * (SUMMAX + 1)
    for p in twin_values:
        for q in cousin_values:
            if p + q <= SUMMAX:
                counts[p + q] += 1

    rows = []
    for n in range(3, NMAX + 1):
        assert counts[2 * n] > 0
        selected = None
        for p in reversed(twin_values):
            q = 2 * n - p
            if 0 <= q <= SUMMAX and cousin[q]:
                selected = (p, q)
                break
        assert selected is not None and valid(n, *selected, prime)
        rows.append([n, counts[2 * n], *selected])

    assert len(rows) == 298 and [counts[2 * n] for n in range(3)] == [0, 0, 0]
    assert nat_sub(3, 4) == 0 and not prime[0] and cousin[3] and twin[3]
    return {
        "schema_version": 1,
        "target_id": "oeis-a401368.R1.H1",
        "method": "Eratosthenes sieve, distinct twin/cousin indicator convolution, descending-p reconstruction",
        "sources": sources,
        "required_n_inclusive": [3, NMAX],
        "vacuous_n": [0, 1, 2],
        "prime_table_limit": PRIMEMAX,
        "prime_values": [v for v, ok in enumerate(prime) if ok],
        "twin_values_through_600": twin_values,
        "cousin_values_through_600": cousin_values,
        "row_columns": ["n", "role_labelled_representation_count", "p", "q"],
        "rows": rows,
        "first_ten_counts_for_n_1_through_10": [counts[2 * n] for n in range(1, 11)],
        "minimum_representation_count": min(row[1] for row in rows),
        "maximum_representation_count": max(row[1] for row in rows),
        "p_greater_than_q_selected_count": sum(row[2] > row[3] for row in rows),
        "both_neighbor_alternatives_preserved": True,
        "subtraction": "natural truncation: a-b if a>=b, else0",
        "p_q_ordering_required": False,
        "prior_reduction_and_finite_verification_credit": "@dogaozden",
        "parent_conjecture_credit": "Ali Ashter, as recorded in the supplied statement",
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
    }


if __name__ == "__main__":
    result = compute()
    destination = Path(__file__).with_name("INDEPENDENT_ENUMERATION.json")
    destination.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"status": "PASS_EXACT_SIEVE_AND_CONVOLUTION", "rows": len(result["rows"]),
                      "first": result["rows"][0], "last": result["rows"][-1],
                      "minimum_count": result["minimum_representation_count"],
                      "maximum_count": result["maximum_representation_count"],
                      "first_ten_counts": result["first_ten_counts_for_n_1_through_10"],
                      "p_greater_than_q_count": result["p_greater_than_q_selected_count"],
                      "output_sha256": sha(destination.read_bytes()), "lean_run_performed": False}, indent=2))
