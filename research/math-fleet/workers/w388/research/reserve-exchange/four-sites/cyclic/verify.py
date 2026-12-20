"""Directly verify the complete registered-prime cover and its cyclic obstruction."""
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
import json


def main():
    cert = json.loads(Path(__file__).with_name("cover-379.json").read_text())
    lo, hi = cert["interval"]
    primes = [n for n in range(2, cert["cutoff"] + 1)
              if all(n % d for d in range(2, isqrt(n) + 1))]
    fixed = cert["fixed"]
    rows, anchors, sites = cert["reserves"], cert["anchors"], cert["exposed"]
    donor = cert["donor"]
    assert sorted([p for p, _ in fixed] + rows + [donor["prime"]]) == primes
    assert all(0 <= residue < p for p, residue in fixed)
    assert len(rows) == len(anchors) == len(sites) == 4
    assert len(set(anchors + sites)) == 8 and all(p*p > hi - lo + 1 for p in rows)
    survivors = [n for n in range(lo, hi + 1) if all(n % p != r for p, r in fixed)]
    assert sorted(anchors + sites) == survivors
    assert [n for n in survivors if n % donor["prime"] != donor["residue"]] == sorted(anchors)
    for n in range(lo, hi + 1):
        assert (any(n % p == r for p, r in fixed) or n % donor["prime"] == donor["residue"]
                or any(n % p == anchor % p for p, anchor in zip(rows, anchors)))
    classes = []
    for i, n in enumerate(sites):
        options = {(r, j) for r, p in enumerate(rows) for j, u in enumerate(anchors)
                   if n % p == u % p}
        assert options == {(r, (i + r) % 4) for r in range(4)}
        classes.append(options)
    assert all(not (a & b) for a, b in combinations(classes, 2))
    hist = [0] * 5
    for assignment in permutations(range(4)):
        ignored = sum(not any((r, j) in choices for r, j in enumerate(assignment))
                      for choices in classes)
        hist[ignored] += 1
    assert hist == cert["missed_sites_histogram"] == [0, 16, 4, 4, 0]
    assert all(len({n % p for n in anchors}) == 4 for p in rows)
    print(json.dumps({"prime_count": len(primes), "fixed_rows": len(fixed),
                      "survivors": survivors, "valid_donor_cover": True,
                      "degrees": [len(g) for g in classes], "miss_histogram": hist}))


if __name__ == "__main__":
    main()
