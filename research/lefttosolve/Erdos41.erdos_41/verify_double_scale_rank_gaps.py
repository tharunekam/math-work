#!/usr/bin/env python3
"""Validate the common old-prefix budget with arbitrary per-shell rank lengths."""
from itertools import combinations_with_replacement, product


def greedy_prefix(seed, length):
    seq = sorted(seed)
    occupied = {sum(t) for t in combinations_with_replacement(seq, 3)}
    while len(seq) < length:
        v = seq[-1] + 1
        while True:
            extra = [v + a + b for a, b in combinations_with_replacement(seq, 2)]
            extra += [2 * v + a for a in seq] + [3 * v]
            if len(set(extra)) == len(extra) and not occupied.intersection(extra):
                break
            v += 1
        seq.append(v)
        occupied.update(extra)
    return seq


def main():
    cases = rows = 0
    for seed in ([1, 2], [2, 7], [1, 9, 12]):
        data = [None] + greedy_prefix(seed, 32)
        for H in range(1, data[8], 3):
            old = [x for x in data[1:] if x <= H]
            shells = [n for n in (4, 8, 16, 32) if H < data[n // 2]]
            for ms in product(*(range(1, min(3, n // 2) + 1) for n in shells)):
                total = 0
                codes = set()
                for n, m in zip(shells, ms):
                    for i in range(n // 2, n - m + 1):
                        if data[i + m] - data[i] > H:
                            continue
                        total += m
                        for d in range(1, m + 1):
                            for x in old:
                                code = x + data[i] - data[i + d]
                                assert -H <= code <= H and code not in codes
                                codes.add(code)
                assert len(codes) == len(old) * total <= 2 * H + 1
                cases += 1
                rows += len(codes)
    print(f"{cases} multiscale budgets and {rows} sorted integer rows pass")


if __name__ == "__main__":
    main()
