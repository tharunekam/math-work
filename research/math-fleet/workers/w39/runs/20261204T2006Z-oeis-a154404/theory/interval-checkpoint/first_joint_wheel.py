"""Enumerate the full admissible shift mask for the first positive member of the joint wheel."""

import json
from bisect import bisect_right
from collections import Counter
from math import prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def terms(limit):
    fib = []
    a, b = 1, 2  # F_2=1, F_3=2; using distinct Fibonacci values suffices.
    while a <= limit:
        fib.append(a)
        a, b = b, a + b
    cats = []
    t, c = 1, 1  # C_0=C_1=1. Keep one copy.
    while c <= limit:
        cats.append(c)
        c = 2 * (2 * t + 1) * c // (t + 2)
        t += 1
    return fib, cats


def profile(residues=None, lower=0):
    residues = (dict(residues) if residues is not None else
                {int(p): v for p, v in json.loads((HERE / "weighted-joint-55.json").read_text()).items()})
    residues[2] = 1
    modulus = prod(residues)
    r = sum(v * (modulus // p) * pow(modulus // p, -1, p) for p, v in residues.items()) % modulus
    n = lower + (r - lower) % modulus
    fib, cats = terms(n)
    fib_set = set(fib)
    fibre = {p: {} for p in residues}
    for p, row in fibre.items():
        for i, f in enumerate(fib):
            b = f % p
            row[b] = row.get(b, 0) | (1 << i)
    by_t = []
    cells = []
    eligible = 0
    equal_prime_hits = []
    for t, c in enumerate(cats, 1):
        a = bisect_right(fib, n - c - 3)
        valid = (1 << a) - 1
        eligible += a
        excluded = 0
        for p, r in residues.items():
            excluded |= fibre[p].get((r - c) % p, 0)
            if p > 2 and n - c - p in fib_set:
                equal_prime_hits.append([n - c - p, t, p])
        surviving = valid & ~excluded
        if surviving:
            by_t.append([t, surviving.bit_count()])
        while surviving:
            bit = surviving & -surviving
            i = bit.bit_length() - 1
            cells.append((i, t - 1))
            surviving -= bit
    report = {
        "n": str(n), "modulus": str(modulus),
        "bitlength_n": n.bit_length(), "bitlength_modulus": modulus.bit_length(),
        "distinct_fibonacci_terms": len(fib), "distinct_catalan_terms": len(cats),
        "eligible_pairs_before_parity": eligible, "surviving_pairs": len(cells),
        "surviving_distinct_rows": len(by_t), "surviving_odd_Catalan_rows": [t for t, _ in by_t if t & (t+1) == 0],
        "surviving_pairs_by_catalan_index": by_t,
        "largest_surviving_rows": sorted(by_t, key=lambda v: -v[1])[:12],
        "residual_equals_odd_wheel_prime": equal_prime_hits,
    }
    return report, fib, cats, cells


if __name__ == "__main__":
    report, _, _, _ = profile()
    (HERE / "first-joint-wheel.json").write_text(json.dumps(report, indent=2) + "\n")
    for key in report:
        if key not in {"n", "modulus", "surviving_pairs_by_catalan_index"}:
            print(key, report[key])
