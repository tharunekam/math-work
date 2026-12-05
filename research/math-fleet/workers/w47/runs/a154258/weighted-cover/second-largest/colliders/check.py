"""Prove and enumerate every residue class over a prime >2000 holding >4 shifts."""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import tempfile

HEIGHT = 10 ** 13
THRESHOLD = 2000
CAP = 4
SIEVE_LIMIT = 200000


def witness_sets():
    fib = [1, 2]
    while fib[-1] <= HEIGHT:
        fib.append(sum(fib[-2:]))
    shifts = [set(), set()]
    for linear in fib:
        for base in fib:
            value = linear + base ** 2
            if value <= HEIGHT and (linear % 2 or base % 2):
                shifts[1 - value % 2].add(value)
    return [sorted(s) for s in shifts]


def factor_batch(numbers):
    """Use GNU factor as an untrusted supplier of factorizations; check products."""
    with tempfile.TemporaryFile(mode="w+") as inputs:
        for n in numbers:
            print(n, file=inputs)
        inputs.seek(0)
        with subprocess.Popen(["factor"], stdin=inputs, stdout=subprocess.PIPE, text=True) as run:
            for n in numbers:
                name, colon, text = run.stdout.readline().partition(":")
                factors = tuple(map(int, text.split()))
                assert colon and int(name) == n and all(p >= 2 for p in factors) and prod(factors) == n
                yield n, factors
            assert not run.stdout.readline() and run.wait() == 0


def certify_primes(initial):
    """Prove all supplied factors by a sieve or complete predecessor Lucas certificates."""
    base = bytearray([1]) * (SIEVE_LIMIT + 1)
    base[:2] = b"\x00\x00"
    for p in range(2, isqrt(SIEVE_LIMIT) + 1):
        if base[p]:
            start = p * p
            base[start::p] = b"\x00" * ((SIEVE_LIMIT - start) // p + 1)
    closure = set(initial)
    todo = {q for q in closure if q > SIEVE_LIMIT}
    predecessor = {}
    while todo:
        more = set()
        for n, fs in factor_batch(sorted(q - 1 for q in todo)):
            predecessor[n + 1] = set(fs)
            more.update(fs)
        more.difference_update(closure)
        closure.update(more)
        todo = {p for p in more if p > SIEVE_LIMIT}
    for q in sorted(closure):
        if q <= SIEVE_LIMIT:
            assert base[q], q
            continue
        for p in predecessor[q]:
            # The complete p-power part of q-1 must divide r-1 at every prime r|q.
            for a in range(2, 257):
                if pow(a, q - 1, q) == 1 and gcd(pow(a, (q - 1) // p, q) - 1, q) == 1:
                    break
            else:
                raise ValueError(f"Lucas witness missing for {q}, {p}")
    return {"distinct_factors_proved_prime": len(initial), "lucas_nodes": len(predecessor),
            "sieve_nodes": len(closure) - len(predecessor)}


def inspect(shifts, parity, write_tsv):
    # Five distinct indices have two equal positions modulo four, even when
    # the numerical shift values span the full height range.
    differences = {v-u for j in range(CAP) for u, v in combinations(shifts[j::CAP], 2)}
    factors = set()
    for _, fs in factor_batch(sorted(differences)):
        factors.update(fs)
    proof = certify_primes(factors)
    high = {}
    rows = []
    for q in sorted(factors):
        if q <= THRESHOLD:
            continue
        freq = Counter(n % q for n in shifts)
        maximum = max(freq.values())
        if maximum <= CAP:
            continue
        high[q] = maximum
        for r, count in sorted(freq.items()):
            if count > CAP:
                support = [i for i, n in enumerate(shifts) if n % q == r]
                assert len(support) == count
                rows.append([q, r, *support])
    tsv = "".join("\t".join(map(str,row)) + "\n" for row in rows).encode()
    path = Path(__file__).with_name(f"parity-{parity}.tsv")
    if write_tsv:
        path.write_bytes(tsv)
    else:
        assert path.read_bytes() == tsv, f"Support file differs: {path}"
    max_size = max(high.values())
    return {
        "shift_count": len(shifts), "largest_shift": shifts[-1],
        "shifts_sha256_decimal_lines": hashlib.sha256("".join(f"{n}\n" for n in shifts).encode()).hexdigest(),
        "distinct_same_bucket_differences": len(differences), "factor_verification": proof,
        "candidate_primes_above_threshold": sum(q > THRESHOLD for q in factors),
        "retained_prime_count": len(high), "retained_class_count": len(rows),
        "maximum": max_size, "maximizing_primes": [q for q in high if high[q] == max_size],
        "maximizing_class_residues": [[row[0],row[1]] for row in rows if len(row)-2 == max_size],
        "histogram_of_prime_maxima_above_cap": dict(sorted(Counter(high.values()).items())),
        "histogram_of_class_sizes_above_cap": dict(sorted(Counter(len(row)-2 for row in rows).items())),
        "supports_sha256": hashlib.sha256(tsv).hexdigest(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-tsv", action="store_true", help="regenerate the two support tables")
    args = parser.parse_args()
    even, odd = witness_sets()
    print(json.dumps({"height": HEIGHT, "threshold_strict": THRESHOLD, "cap": CAP,
                      "even_input": inspect(even, 0, args.write_tsv),
                      "odd_input": inspect(odd, 1, args.write_tsv)}, indent=2))
