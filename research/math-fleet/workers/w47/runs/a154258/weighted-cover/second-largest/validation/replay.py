"""Verify the B97 branch certificates without implementing the weight generator."""
from collections import Counter
import gzip
import hashlib
from io import BytesIO
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path


def primes_through(n):
    return [p for p in range(3, n + 1, 2) if all(p % d for d in range(2, isqrt(p) + 1))]


def shifts_at_height(parity):
    height = 10 ** 13
    f = [1, 2]
    while sum(f[-2:]) <= height:
        f.append(sum(f[-2:]))
    return sorted({a+b*b for a in f for b in f
                   if b <= isqrt(height-a) and (a % 2 or b % 2) and (a+b*b) % 2 != parity})


def check_tree(parity, small_primes):
    free = (10, 12)[parity]
    shifts = shifts_at_height(parity)
    tree_file = Path(__file__).with_name(("even", "odd")[parity] + ".tree.gz")
    payload = tree_file.read_bytes()
    stream = BytesIO(gzip.decompress(payload))
    stats = Counter()
    min_margin = None
    max_depth = 0
    columns = [[s % p for s in shifts] for p in small_primes]

    def visit(rows, depth):
        nonlocal min_margin, max_depth
        max_depth = max(max_depth, depth)
        entry = stream.read(1)
        assert len(rows) > free
        if entry == b"X":
            assert depth == len(small_primes)
            stats["terminal"] += 1
        elif entry == b"B":
            stats["branch"] += 1
            p = small_primes[depth]
            col = columns[depth]
            for r in range(p):
                visit([i for i in rows if col[i] != r], depth + 1)
        else:
            assert entry == b"L"
            weights = stream.read(len(rows))
            assert len(weights) == len(rows) and all(w <= 128 for w in weights)
            # k omitted rows contribute at most 128*k, independently of any
            # overlap in the small-prime residue classes.
            upper = 128 * free
            for j in range(depth, len(small_primes)):
                buckets = [0] * small_primes[j]
                col = columns[j]
                for i, w in zip(rows, weights):
                    buckets[col[i]] += w
                upper += max(buckets)
            margin = sum(weights) - upper
            assert margin > 0
            min_margin = margin if min_margin is None else min(min_margin, margin)
            stats["leaf"] += 1

    visit(list(range(len(shifts))), 0)
    assert not stream.read(1)
    return {"parity": parity, "rows": len(shifts), "wildcards": free, "primes": len(small_primes),
            "stats": dict(stats), "minimum_integer_margin": min_margin, "maximum_depth": max_depth,
            "proof_sha256": hashlib.sha256(payload).hexdigest()}


def two_column_regression():
    domain = list(product(range(2), range(3)))
    examples = equality = positive_certificate = 0
    for subset in range(1, 1 << len(domain)):
        rows = [a for i, a in enumerate(domain) if (subset >> i) & 1]
        gap = min(sum(x != a and y != b for x, y in rows) for a, b in domain)
        for weights in product((0, 1, 2), repeat=len(rows)):
            caps = sum(max(sum(w for w, row in zip(weights, rows) if row[col] == r)
                           for r in range(limit)) for col, limit in enumerate((2, 3)))
            head = sum(weights) - caps
            for free in range(len(rows) + 1):
                examples += 1
                if head > 2 * free:
                    assert free < gap
                    positive_certificate += 1
                elif head == 2 * free and free >= gap and any(weights):
                    equality += 1
    assert positive_certificate and equality
    return {"tested": examples, "true_infeasibility_cuts": positive_certificate,
            "equality_cases_with_actual_cover_nonzero_weights": equality}


if __name__ == "__main__":
    primes = primes_through(2300)
    small = [p for p in primes if p <= 97]
    minimum_second = next(p for p in primes if p > 97)
    minimum_largest = next(p for p in primes if p > 2200)
    factors = primes[:23] + [minimum_second, minimum_largest]
    assert len(small) == 24 and sorted(set(factors)) == factors
    print(json.dumps({"even": check_tree(0, small), "odd": check_tree(1, small),
                      "two_column_regression": two_column_regression(),
                      "odd_radical_lower_bound": prod(factors), "minimizing_factors": factors}, indent=2))
