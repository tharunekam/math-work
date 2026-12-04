"""Exact finite exhaustion of possible small-prime covers of the even Fibonacci terms."""

from math import lcm


def cycle(prime):
    a, b = 0, 1
    values = []
    while True:
        values.append(a)
        for _ in range(3):
            a, b = b, (a + b) % prime
        if (a, b) == (0, 1):
            return values


def cover(primes):
    cycles = [cycle(p) for p in primes]
    period = lcm(*(len(seq) for seq in cycles))
    masks = []
    for p, seq in zip(primes, cycles):
        residues = [0] * p
        for j in range(period):
            residues[seq[j % len(seq)]] |= 1 << j
        masks.append(residues)
    nodes = 0

    def visit(free, uncovered):
        nonlocal nodes
        nodes += 1
        if not uncovered:
            return []
        # Upper bound allows overlaps, so pruning here cannot hide a valid assignment.
        max_coverage = sum(max((v & uncovered).bit_count() for v in masks[i]) for i in free)
        if max_coverage < uncovered.bit_count():
            return None
        j = (uncovered & -uncovered).bit_length() - 1
        # A completion must assign at least one free prime to cover index j.
        for i in free:
            r = cycles[i][j % len(cycles[i])]
            tail = visit(tuple(k for k in free if k != i), uncovered & ~masks[i][r])
            if tail is not None:
                return [(primes[i], r), *tail]
        return None

    solution = visit(tuple(range(len(primes))), (1 << period) - 1)
    return period, nodes, solution


if __name__ == "__main__":
    period, nodes, solution = cover((3, 5, 7, 11, 13, 17, 19))
    assert period == 1680 and nodes == 1925 and solution is None
    print("No single cover from odd primes through 19, with", period, "cells and", nodes, "nodes.")
    print("Adding 23 admits a cover:", cover((3, 5, 7, 11, 13, 17, 19, 23))[2])
