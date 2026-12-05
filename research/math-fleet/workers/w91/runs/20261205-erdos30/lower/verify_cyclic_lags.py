#!/usr/bin/env python3
"""Exhaustively compare sorted modular lag, wrap, sum and uniqueness identities."""
from hashlib import sha1
from itertools import combinations
import json
from pathlib import Path


def replay():
    counters = dict(nonempty_subsets=0, sidon_subsets=0, lag_atoms=0,
                    positive_lag_atoms=0, sidon_positive_lag_atoms=0)
    example = {}
    for modulus in range(2, 15):
        for k in range(1, modulus + 1):
            for marks in combinations(range(modulus), k):
                counters["nonempty_subsets"] += 1
                unordered_sums = [(a + b) % modulus for t, a in enumerate(marks)
                                  for b in marks[t:]]
                is_sidon = len(set(unordered_sums)) == len(unordered_sums)
                ordered_differences = [(a - b) % modulus for a in marks for b in marks
                                       if a != b]
                assert is_sidon == (len(set(ordered_differences)) == len(ordered_differences))
                counters["sidon_subsets"] += is_sidon
                previous = [0] * k
                gaps = [(marks[(i + 1) % k] - marks[i]) % modulus for i in range(k)]
                seen = set()
                for j in range(k):
                    row = [(marks[(i + j) % k] - marks[i]) % modulus for i in range(k)]
                    counters["lag_atoms"] += k
                    assert sum(row) == j * modulus
                    assert sum((i + j >= k) for i in range(k)) == j
                    for i, atom in enumerate(row):
                        assert atom + marks[i] == marks[(i + j) % k] + (i + j >= k) * modulus
                        if j:
                            assert 0 < atom < modulus
                            assert atom == previous[i] + gaps[(i + j - 1) % k]
                    if j:
                        counters["positive_lag_atoms"] += k
                        if is_sidon:
                            assert len(set(row)) == k and not seen.intersection(row)
                            seen.update(row)
                            counters["sidon_positive_lag_atoms"] += k
                    previous = row
                    if modulus == 13 and marks == (0, 1, 3, 9):
                        example[j] = row
    name = "SingerCyclicLags.lean"
    source = Path(__file__).with_name(name).read_bytes()
    source_sha = sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
    return dict(module=name, module_git_blob=source_sha, modulus_range=[2, 14],
                coverage=counters, zmod13_rows=example, result="PASS")


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
