"""Compute and verify finite witnesses to Sun's partition-prime conjecture.

The TSV stores decimal n, p(n), q(n), k, and k*p(n)*q(n)*(p(n)-q(n))-1.
Use python-flint==0.9.0. Repeating the command recomputes every row.
"""
import argparse
import csv
import hashlib
import json
import os
import platform
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import flint
from flint import fmpz


def partitions(N):
    ordinary = [1] + [0] * N
    distinct = ordinary.copy()
    for part in range(1, N + 1):
        for n in range(part, N + 1):
            ordinary[n] += ordinary[n - part]
        for n in range(N, part - 1, -1):
            distinct[n] += distinct[n - part]
    return ordinary, distinct


def pentagonal_counts(N):
    # Product (1-x)(1-x²)... has terms 1 and (-1)^j*x^{j(3j±1)/2}.
    terms = []
    j = 1
    while j * (3 * j - 1) // 2 <= N:
        for g in (j * (3 * j - 1) // 2, j * (3 * j + 1) // 2):
            if g <= N:
                terms.append((g, (-1) ** j))
        j += 1
    ordinary = [1] + [0] * N
    distinct = [1] + [0] * N
    for n in range(1, N + 1):
        ordinary[n] = -sum(s * ordinary[n - g] for g, s in terms if g <= n)
        # Distinct-part series is the ordinary series times product(1-x^(2j)).
        distinct[n] = ordinary[n] + sum(s * ordinary[n - 2*g] for g, s in terms if 2*g <= n)
    return ordinary, distinct


def witness(row):
    n, p, q = row
    product = fmpz(p) * q * (p - q)
    for k in range(1, n + 1):
        candidate = k * product - 1
        if candidate.is_probable_prime() and candidate.is_prime():
            return n, p, q, k, int(candidate)
    raise ValueError(f"no prime witness for n={n}")


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--out", type=Path, default=Path.cwd())
    args = parser.parse_args()
    if not (2 <= args.first <= args.last and args.workers >= 1):
        raise ValueError("require 2 <= first <= last and workers > 0")
    if not args.out.is_dir():
        raise ValueError("output directory does not exist")
    p, q = partitions(args.last)
    if (p, q) != pentagonal_counts(args.last):
        raise ArithmeticError("partition tables disagreed")
    prefix = f"partition-primes-{args.first}-{args.last}"
    final = args.out / (prefix + ".tsv")
    temporary = final.with_name(final.name + f".{os.getpid()}.part")
    ranges = range(args.first, args.last + 1)
    inputs = ((n, p[n], q[n]) for n in ranges)
    maximum_k = 0
    max_rows = []
    largest_prime = 0
    first_values = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool, temporary.open("w", encoding="ascii", newline="") as fp:
        writer = csv.writer(fp, delimiter="\t", lineterminator="\n")
        writer.writerow(("n", "p", "q", "k", "prime"))
        for expected, (n, pn, qn, k, N) in zip(ranges, pool.map(witness, inputs, chunksize=1), strict=True):
            if n != expected or not (1 <= k <= n and 0 < qn < pn and N == k * pn * qn * (pn - qn) - 1):
                raise ArithmeticError(f"row check failed at {n}")
            writer.writerow((n, pn, qn, k, N))
            if k > maximum_k:
                maximum_k, max_rows = k, [n]
            elif k == maximum_k:
                max_rows.append(n)
            largest_prime = max(largest_prime, N)
            if len(first_values) < 16:
                first_values.append(k)
            if n == args.first + 15 or n % 128 == 0:
                fp.flush()
                print(f"verified through {n}, maximum k {maximum_k}, first witnesses {first_values}", flush=True)
    temporary.replace(final)
    receipt = {
        "problem": "oeis-a239207.R1.H2",
        "claim_commit": "aa2cb14",
        "scope": "Complete exact finite interval of individual instances of the registered infinite tail",
        "first": args.first, "last": args.last, "total_rows": len(ranges),
        "counting": [
            "Ascending ordinary and descending distinct-part generating function dynamic programs",
            "Euler pentagonal recurrence for p, and q(x)=p(x)*product_{j>=1}(1-x^(2j)) for q",
        ],
        "partition_entries_compared": 2 * (args.last + 1),
        "search": "Try k=1 through n in order. FLINT probable-prime screening precedes the rigorous fmpz.is_prime decision.",
        "proof_routine": "python-flint fmpz.is_prime (FLINT fmpz_is_prime)",
        "proof_reference": "https://flintlib.org/doc/fmpz/fmpz_is_prime.html",
        "python_flint": flint.__version__, "flint": flint.__FLINT_VERSION__, "python": platform.python_version(),
        "maximum_k": maximum_k, "maximum_k_indices": max_rows,
        "largest_prime_digits": len(str(largest_prime)),
        "first_k": first_values, "data": final.name, "data_sha256": digest(final),
        "source_sha256": digest(Path(__file__)),
        "replay": f"python verify_partition_tail.py {args.first} {args.last} --workers {args.workers}",
    }
    receipt_file = args.out / (prefix + ".json")
    receipt_file.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{final.name} {digest(final)}; {receipt_file.name} {digest(receipt_file)}", flush=True)


if __name__ == "__main__":
    main()
