"""Reconstruct all unrestricted maximizing phases from Ziller's balanced rows.

Install-free usage: python3 replay.py
Add the path to arXiv:1903.11973v2's remainders_c.txt to compare all input rows.
"""

from collections import Counter
from pathlib import Path
import hashlib
import json
import math
import re
import sys

HERE = Path(__file__).resolve().parent


def prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def source_rows(path):
    ranks = {}
    data = None
    for line in path.read_text().splitlines():
        header = re.match(r"k=(\d+), p_k=(\d+), q_k=(\d+), Omega\(k\)=(\d+), n_cov=(\d+)", line)
        if header:
            k, pk, _, width, count = map(int, header.groups())
            data = ranks[str(k)] = dict(width=width, threshold=pk, rows=[], count=count)
        elif data is not None and line.startswith("primes"):
            primes = list(map(int, line.split()[1:]))
        elif data is not None and re.match(r"^\s*\d+\s+\d+\s+\*", line):
            values = line.split("*", 1)[1].split()
            assert len(values) == len(primes)
            data["rows"].append(tuple((p, int(r)) for p, r in zip(primes, values) if r != "."))
    return ranks


def decode(seed):
    return [tuple((p, r) for p, r in zip(seed["primes"], values) if r is not None)
            for values in seed["profiles"]]


def enumerate_rank(k, seed, collect=None):
    width, threshold = seed["width"], seed["threshold"]
    late = [p for p in range(threshold + 1, width) if prime(p)]
    whole = (1 << width) - 1
    masks = {}

    def mask(row):
        if row not in masks:
            p, r = row
            if p == 0:
                masks[row] = 1 << (r - 1)
            else:
                masks[row] = sum(1 << (n - 1) for n in range(r or p, width + 1, p))
        return masks[row]

    seeds = decode(seed)
    for rows in seeds:
        assert len(rows) == k - 1 and len(dict(rows)) == k - 1
        assert all(prime(p) and 0 <= r < p for p, r in rows)
        assert all(p > 2 for p, _ in rows)
    assert len(seeds) == len(set(seeds))
    queue = list(seeds)
    seen, supports = set(), Counter()
    transitions = 0
    while queue:
        rows = queue.pop()
        if rows in seen:
            continue
        seen.add(rows)
        left = [0]
        for row in rows:
            left.append(left[-1] | mask(row))
        assert left[-1] == whole
        right = 0
        available = [p for p in late if all(p != q for q, _ in rows)]
        fixed = tuple(p for p, _ in rows if p)
        supports[((2,) + fixed, len(rows) - len(fixed))] += 1
        for j in range(len(rows) - 1, -1, -1):
            p, _ = rows[j]
            exclusive = whole ^ (left[j] | right)
            assert exclusive
            right |= mask(rows[j])
            if not p or p > threshold or exclusive.bit_count() != 1:
                continue
            position = exclusive.bit_length()
            remaining = rows[:j] + rows[j+1:]
            for new_prime in available + [0]:
                r = position % new_prime if new_prime else position
                queue.append(tuple(sorted(remaining + ((new_prime, r),))))
                transitions += 1
    strings = sorted("/".join(f"{p}:{r}" for p, r in rows) for rows in seen)
    digest = hashlib.sha256(("\n".join(strings) + "\n").encode()).hexdigest()
    if collect is not None:
        collect.update(seen)
    return len(seen), transitions, supports, digest


def main():
    seeds = json.loads((HERE / "balanced-input.json").read_text())
    expected = json.loads((HERE / "census.json").read_text())
    patterns = json.loads((HERE / "support-patterns.json").read_text())
    if len(sys.argv) > 1:
        raw = source_rows(Path(sys.argv[1]))
        for k, seed in seeds.items():
            assert (seed["threshold"], seed["width"]) == (raw[k]["threshold"], raw[k]["width"])
            assert len(decode(seed)) == raw[k]["count"]
            assert decode(seed) == raw[k]["rows"]
        print("Every seed residue agrees with the supplied original arXiv ancillary file.")
    total = 0
    for k, seed in seeds.items():
        states, transitions, counts, digest = enumerate_rank(int(k), seed)
        total += states
        receipt = expected[k]
        assert states == receipt["normalized"] and transitions == receipt["substitutions"]
        assert digest == receipt["phaseDigest"]
        assert len(counts) == receipt["supports"]
        want = {(tuple(row["finite"]), row["free"]): row["orientations"] for row in patterns[k]}
        assert counts == want
        coeff = Counter(d for _, d in counts)
        assert [coeff[d] for d in range(max(coeff) + 1)] == receipt["coefficients"]
        print(f"rank {k}: {states} normalized phases and {len(counts)} support patterns")
    assert total == 12186
    assert sum(len(group) for group in patterns.values()) == 973


if __name__ == "__main__":
    main()
