"""Verify the private-anchor statistics and each full reassignment, using Python 3."""
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            count = (limit - p * p) // p + 1
            flags[p * p::p] = bytes(count)
    return [p for p in range(2, limit + 1) if flags[p]]


def original_owners(classes, gap):
    owners = [[] for _ in range(gap)]
    for p, residue in classes.items():
        assert 0 <= residue < p
        for n in range(residue or p, gap, p):
            owners[n].append(p)
    assert all(owners[1:])
    return owners


def analyze(owners, classes, summary):
    counts = Counter(row[0] for row in owners if len(row) == 1)
    cutoff = isqrt(len(owners) - 1) + 1
    assert cutoff == summary["Q"]
    anchors = {row[0]: n for n, row in enumerate(owners)
               if len(row) == 1 and row[0] >= cutoff and counts[row[0]] == 1}
    assert len(anchors) == summary["N"]
    short_sets = Counter(tuple(row) for row in owners
                         if 2 <= len(row) <= 3 and all(p in anchors for p in row))
    counts_by_size = Counter()
    for row, occurrences in short_sets.items():
        counts_by_size[len(row)] += occurrences
    assert counts_by_size[2] == summary["E2"]
    assert counts_by_size[3] == summary["E3"]

    total = dirty = 0
    longest = 1
    for p in anchors:
        buckets = defaultdict(list)
        for owner, site in anchors.items():
            buckets[site % p].append(owner)
        longest = max(longest, max(map(len, buckets.values())))
        for group in buckets.values():
            for a, b in combinations(group, 2):
                assert p != a and p != b
                total += 1
                triple = sorted([p, a, b])
                excluded = tuple(triple) in short_sets or any(
                    pair in short_sets for pair in combinations(triple, 2))
                dirty += int(excluded)
    assert (longest, total, dirty) == (summary["L"], summary["T"], summary["dirty"])
    assert total - dirty == summary["clean"]
    return anchors


def check_repair(owners, anchors, classes, proof, summary):
    updated = dict(classes)
    used = set()
    for row in proof["reassignment"]:
        divisor = row["prime"]
        assigned = row["otherPrime"]
        free = row["freePrime"]
        block = {divisor, assigned, free}
        assert len(block) == 3 and not (block & used)
        used.update(block)
        a, b = row["coveredPair"]
        assert {a, b} == {anchors[assigned], anchors[free]}
        assert a % divisor == b % divisor
        assert anchors[divisor] == row["coveredSingleton"]
        assert row["exteriorTarget"] >= len(owners) or row["exteriorTarget"] <= 0
        updated[divisor] = a % divisor
        updated[assigned] = anchors[divisor] % assigned
        updated[free] = row["exteriorTarget"] % free
    assert len(used) == 3 * proof["freeCount"] == 3 * summary["free"]
    assert proof["freeCount"] == summary["blocks"] and summary["conflicts"] == 0
    assert all(len(row) == 1 or not set(row) <= used for row in owners[1:])
    changed = [[p, r] for p, r in updated.items() if r != classes[p]]
    assert changed == proof["changedRows"]
    left, right = proof["leftEndpoint"], proof["rightEndpoint"]
    assert left <= 0 and right >= len(owners)
    hits = bytearray(right - left + 1)
    for p, residue in updated.items():
        first = (residue - left) % p
        n = (len(hits) - first + p - 1) // p
        hits[first::p] = bytes([1]) * n
    assert hits[0] == hits[-1] == 0 and all(hits[1:-1])
    assert right - left == proof["newWidth"] == proof["newCovered"] + 1


def main():
    rows = json.loads((HERE / "repairs.json").read_text())["examples"]
    for row in rows:
        vector = json.loads((HERE.parent / row["input"]).read_text())
        primes = primes_through(vector["last_prime"])
        assert len(primes) == len(vector["residues"]) == vector["prime_count"]
        classes = dict(zip(primes, vector["residues"]))
        owners = original_owners(classes, vector["gap"])
        anchors = analyze(owners, classes, row["summary"])
        if row["repair"]:
            assert row["repair"]["oldWidth"] == vector["gap"]
            check_repair(owners, anchors, classes, row["repair"], row["summary"])
        print(vector["gap"], len(anchors), row["summary"]["T"],
              row["repair"]["newCovered"] if row["repair"] else vector["gap"] - 1)


if __name__ == "__main__":
    main()
