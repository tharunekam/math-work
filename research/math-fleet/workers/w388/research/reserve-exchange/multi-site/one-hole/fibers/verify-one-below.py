"""Check the defect-one sharpness examples from their actual prime residues."""
import json
from itertools import combinations
from pathlib import Path
from math import prod, isqrt


def audit(row):
    k = row["k"]
    limit = k * (k + 1) // 2 - 1
    tags = row["tags"]
    removed = next(i for i, tag in enumerate(tags) if set(tag) == {"1x", "2x"})
    sites = [int(n) for i, n in enumerate(row["marked_sites"]) if i != removed]
    primes = list(map(int, row["prime_rows"]))
    assert all(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)) for p in primes)
    assert all(max(sites) - min(sites) < p * q for p, q in combinations(primes, 2))
    choices = []
    for p in primes:
        by_residue = {}
        for index, site in enumerate(sites):
            residue = site % p
            by_residue[residue] = by_residue.get(residue, 0) | (1 << index)
        choices.append([0, *by_residue.values()])
    suffix = [0] * (k + 1)
    for i in reversed(range(k)):
        suffix[i] = suffix[i + 1] + max(m.bit_count() for m in choices[i])
    counts = [0, 0]

    def visit(i, union, selected):
        if union.bit_count() + suffix[i] < limit:
            return
        if i < k:
            for mask in choices[i]:
                visit(i + 1, union | mask, selected + [mask])
            return
        assert union.bit_count() == limit
        counts[0] += 1
        for j, mask in enumerate(selected):
            others = 0
            for t, other in enumerate(selected):
                if t != j:
                    others |= other
            if (mask & ~others).bit_count() != 1:
                return
        counts[1] += 1

    visit(0, 0, [])
    return [k, prod(map(len, choices)), limit, *counts]


if __name__ == "__main__":
    bundle = json.loads(Path(__file__).with_name("prime-row-examples.json").read_text())
    actual = [audit(row) for row in bundle["examples"] if row["k"] >= 5]
    assert actual == [[5, 194688, 14, 16, 2], [6, 19101744, 20, 18, 2]]
    print(actual)
