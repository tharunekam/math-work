"""Audit encoding independently by enumerating all endpoint pairs from Lean's domain."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def expected():
    clauses = Counter()
    families = Counter()

    def add(family, lits):
        clause = tuple(sorted(lits))
        clauses[clause] += 1
        families[family] += 1

    for i in range(217):
        if i == 108 or i == 112:
            add("fixed_red", [i + 1])
        if 108 < i < 112:
            add("fixed_blue", [-1 - i])
        for j in range(i + 1, 217):
            # i and j are first and *last* vertices, so the difference determines the step.
            for stride_count, sign, family in [(2, -1, "no_red_3ap"), (14, 1, "no_blue_15ap")]:
                step, remainder = divmod(j - i, stride_count)
                if not remainder:
                    add(family, (sign * (k + 1) for k in range(i, j + 1, step)))
    for d in range(109):
        if d > 0:
            endpoints = [217 - (2 - t) * d for t in range(2)]
            assert all(0 <= i < 217 for i in endpoints)
            add("negated_endpoint_pair", (-1 - i for i in endpoints))
    return clauses, families


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("cnf", type=Path)
    arg.add_argument("reduction", type=Path)
    a = arg.parse_args()
    counts, families = expected()
    actual = Counter()
    data = a.cnf.read_bytes()
    header = None
    for line in data.decode("ascii").splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            assert header is None and words[1] == "cnf" and len(words) == 4
            header = tuple(map(int, words[2:]))
            continue
        row = [int(word) for word in words]
        assert row[-1:] == [0] and all(0 < abs(i) <= 217 for i in row[:-1])
        actual[tuple(sorted(row[:-1]))] += 1
    assert header == (217, sum(actual.values()))
    assert actual == counts, (actual - counts, counts - actual)
    print(json.dumps({
        "target": "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1",
        "encoding": "DIMACS k means that Lean's r(k-1) is true.",
        "cnf_sha256": sha256(data).hexdigest(),
        "reviewed_reduction_sha256": sha256(a.reduction.read_bytes()).hexdigest(),
        "variables": header[0], "clauses": header[1], "family_counts": families,
        "multiset_equality": True, "unit_propagation_result": None,
        "method": "Compared every clause and its multiplicity to an independent endpoint enumeration. The Fin 3/15 source endpoint bounds exclude wrapping. Fin 109 with d>0 gives both conclusion indices on 1..216."
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
