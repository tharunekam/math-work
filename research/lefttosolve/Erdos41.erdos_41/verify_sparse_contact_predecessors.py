#!/usr/bin/env python3
"""Exhaust the predecessor-gap bound independently of the loose cubic cutoff."""
from itertools import combinations


def main():
    tests = 0
    for length in range(1, 14):
        for cardinality in range(1, length + 1):
            for seq in combinations(range(length), cardinality):
                for t in range(1, min(5, length) + 1):
                    for d in range(1, min(6, length) + 1):
                        failure = [k for k in seq
                                   if not any(t <= k - prev <= t + d for prev in seq)]
                        assert len(failure) <= t * (1 + length // d)
                        if failure:
                            first = [k for k in failure if not any(q <= k - t for q in seq)]
                            assert len(first) <= t
                            by_gap = {}
                            for k in failure:
                                if k in first:
                                    continue
                                last = max(prev for prev in seq if prev <= k - t)
                                after = min(prev for prev in seq if prev > last)
                                assert after - last - 1 > d
                                assert after <= k < after + t
                                by_gap.setdefault((last, after), []).append(k)
                            assert all(len(failures) <= t for failures in by_gap.values())
                        tests += 1
    print(f"{tests} finite predecessor tests pass")


if __name__ == "__main__":
    main()
