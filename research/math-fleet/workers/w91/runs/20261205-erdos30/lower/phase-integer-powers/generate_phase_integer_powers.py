#!/usr/bin/env python3
"""Rebuild the three nonprime phase rulers in [211,313] from the immutable archive."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path

ARCHIVE_SHA256 = "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"
ORDERS = (243, 256, 289)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def digits(a, p, k):
    v = []
    for _ in range(k):
        a, r = divmod(a, p)
        v.append(r)
    assert a == 0
    return v


def encode(coeffs, p):
    return sum(c % p * p**i for i, c in enumerate(coeffs))


def multiply(a, b, p, h):
    """Multiply polynomials modulo X^k-h(X), with h in low-degree-first order."""
    k = len(h)
    f = [0] * (2 * k - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            f[i+j] += u*v
    for j in range(len(f)-1, k-1, -1):
        for i in range(k):
            f[j-k+i] += f[j]*h[i]
    return encode(f[:k], p)


def recover(row):
    q, p, k, h, t, n, u, v = row
    assert p**k == q
    modulus = digits(h, p, k)
    coeff = [digits(a, p, k) for a in range(q)]
    times_t = [multiply(coeff[t], a, p, modulus) for a in coeff]
    times_n = [multiply(coeff[n], a, p, modulus) for a in coeff]
    sub = [[encode([a-b for a, b in zip(x, y)], p)
            for y in coeff] for x in coeff]
    period, blank = q*q-1, 2*q+3
    states, hits = set(), []
    u0, v0 = u, v
    for i in range(period):
        assert (u, v) not in states and (u, v) != (0, 0)
        states.add((u, v))
        if u == 1:
            hits.append(i)
        u, v = v, sub[times_t[v]][times_n[u]]
    assert (u, v) == (u0, v0)
    assert len(hits) == q and min(hits) >= blank
    marks = [i-blank+1 for i in hits]
    assert 1 <= min(marks) <= max(marks) <= period-blank == (q-1)**2-5
    return marks, hits


def validate(marks):
    """Check the integer ruler directly, independent of any field assumption."""
    assert marks == sorted(set(marks))
    diffs = [b-a for a, b in itertools.combinations(marks, 2)]
    assert len(set(diffs)) == len(diffs) and min(diffs) > 0
    sums = [a+b for a, b in itertools.combinations_with_replacement(marks, 2)]
    assert len(set(sums)) == len(sums)
    return len(diffs), len(sums)


def lean_source(marks):
    q = len(marks)
    bound = (q-1)**2-5
    parts = [", ".join(map(str, marks[i:i+12])) for i in range(0, q, 12)]
    literal = "[\n    " + ",\n    ".join(parts) + "]"
    return f"""import RowSidonCertificate

/-! An explicit integer Sidon ruler from the archived fifth-site phase at order {q}. -/

namespace W91.PhaseArchive.P{q}

open W91.RowSidonCertificate

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

private def marks : List ℕ := {literal}

theorem interval : {q} ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ({bound} : ℕ)) :=
  interval_of_sidon marks {bound} (by decide +kernel) (by decide +kernel)
    (sidon_of_rows (xs := marks) (by decide +kernel))

end W91.PhaseArchive.P{q}
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    contents = args.archive.read_bytes()
    assert sha256(contents) == ARCHIVE_SHA256
    rows = [list(map(int, line.split())) for line in contents.splitlines()]
    assert len(rows) == 6631
    args.output.mkdir(parents=True, exist_ok=True)
    results = []
    for q in ORDERS:
        [row] = [r for r in rows if r[0] == q]
        marks, hits = recover(row)
        nd, ns = validate(marks)
        module = lean_source(marks).encode()
        name = f"PhaseInteger{q}.lean"
        (args.output / name).write_bytes(module)
        indices = (",".join(map(str, hits))+"\n").encode()
        results.append({"source_row": row, "states_visited": q*q-1, "empty_prefix": 2*q+3,
                        "cardinality": q, "interval_upper": (q-1)**2-5,
                        "first_mark": min(marks), "last_mark": max(marks),
                        "distinct_positive_differences": nd, "distinct_unordered_sums": ns,
                        "hit_indices_csv_sha256": sha256(indices),
                        "module": name, "module_sha256": sha256(module)})
    receipt = {"source_archive_git_blob": "b80f6ae55dead386620b39adc1cc1dea74b710ef",
               "source_archive_sha256": ARCHIVE_SHA256, "rows": results,
               "integer_coordinate": "mark = zero-based hit exponent - (2q+3) + 1",
               "hit_digest_encoding": "ascending zero-based decimal hit indices, comma-separated, one trailing LF"}
    (args.output / "phase_integer_power_replay.json").write_text(
        json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    for r in results:
        print(r["module"], r["first_mark"], r["last_mark"], r["distinct_positive_differences"])


if __name__ == "__main__":
    main()
