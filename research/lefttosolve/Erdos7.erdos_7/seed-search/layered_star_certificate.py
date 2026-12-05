"""Check the layered-star DP, its attaining witness, and the complementary charge."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import subprocess
import tempfile


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
SIZES = tuple(p - 1 for p in PRIMES)
WITNESS = ((1, 1, 1), (0, 0, 0), (0, 2, 2), (1, 3, 3),
           (0, 2, 6), (0, 3, 7), (0, 3, 7))


def complementary_cells(height):
    """Align earlier coprime anchors. Count cells on their free unit coordinates."""
    vertices = set(range(len(PRIMES)))
    # Alignment makes every higher 3^e*q anchor a subset of the aligned 3*q anchor.
    earlier = [(0, j) for j in range(1, len(PRIMES))]
    box = (2**height) * prod(SIZES[1:])

    def charge(support, denominator):
        free = sorted(vertices - support)
        edges = [(i, j) for i, j in earlier if i in free and j in free]
        cells = 0
        for bits in product((0, 1), repeat=len(free)):
            selected = {v for v, bit in zip(free, bits) if bit}
            if not any(i in selected and j in selected for i, j in edges):
                cells += prod(SIZES[v] - 1 for v in free if v not in selected)
        copies, remainder = divmod(box, denominator * prod(SIZES[v] for v in free))
        assert remainder == 0
        return copies * cells

    semiprimes = sorted(combinations(range(1, len(PRIMES)), 2),
                        key=lambda t: (prod(SIZES[j] for j in t), prod(PRIMES[j] for j in t)))
    pair_cost = 0
    for i, j in semiprimes:
        pair_cost += charge({i, j}, SIZES[i] * SIZES[j])
        earlier.append((i, j))
    tail_cost = 0
    tail_count = 0
    for e in range(height + 1):
        for leaf_bits in product((0, 1), repeat=len(PRIMES) - 1):
            support = {j for j, bit in enumerate(leaf_bits, start=1) if bit}
            if e:
                support.add(0)
            if len(support) < 3:  # All two-prime supports were charged by the initial groups.
                continue
            weight_denominator = 2**e * prod(SIZES[j] for j in support if j != 0)
            tail_cost += charge(support, weight_denominator)
            tail_count += 1
    return box, pair_cost, tail_cost, tail_count


if __name__ == "__main__":
    source = Path(__file__).resolve().with_name("layered_star.cc")
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as directory:
        binary = Path(directory).resolve() / "layered_star"
        subprocess.run(["c++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(binary)], check=True, timeout=60)
        minimum = int(subprocess.check_output([str(binary)], text=True, timeout=60))

    states = [
        prod(d - sum((s % 2 == a, s % 4 == b, s % 8 == c))
             for d, (a, b, c) in zip(SIZES[1:], WITNESS)) for s in range(8)
    ]
    assert sum(states) == minimum == 64515600
    box, pairs, tail, tail_count = complementary_cells(3)
    assert box == 145981440 and pairs + tail == 64174119 and tail_count == 459
    holes = minimum - pairs - tail
    assert holes == 341481 > 4 * 2**7 - 1
    box4, pairs4, tail4, count4 = complementary_cells(4)
    horizon = Fraction(pairs4 + tail4, box4) - Fraction(minimum, box)
    assert horizon == Fraction(1326601, 97320960) > 0
    result = {
        "period": 27 * prod(PRIMES[1:]),
        "box_cells": box,
        "star_anchors": 21,
        "star_missed_cells": minimum,
        "explicit_witness_state_counts": states,
        "later_semiprimes": 21,
        "later_semiprime_charge": pairs,
        "tail_divisors": tail_count,
        "tail_charge": tail,
        "coverage_upper": str(Fraction(box - holes, box)),
        "uncovered_residues_lower": holes,
        "divisor_count_minus_one": 4 * 2**7 - 1,
        "height_four_remainder": str(Fraction(pairs4 + tail4, box4)),
        "height_four_remainder_minus_attained_star_miss": str(horizon),
        "source_sha256": {p.name: sha256(p.read_bytes()).hexdigest()
                          for p in (source, Path(__file__).resolve())},
    }
    print(json.dumps(result, indent=2))

