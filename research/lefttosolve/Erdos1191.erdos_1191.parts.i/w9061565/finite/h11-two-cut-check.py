"""Check the two-gap certificate for the specified H11 ruler using unordered sums."""

from collections import defaultdict
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys


WITNESS_SHA256 = "5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd"
COVER = ["cut", "shift", "i", "j", "u", "v"]
RESIDUAL = ["cut", "shift", "second_cut", "second_shift", "i", "j", "u", "v"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(path, fields):
    with path.open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream)
        require(next(reader, None) == fields, f"unexpected header in {path}")
        for line_number, row in enumerate(reader, 2):
            require(len(row) == len(fields), f"bad field count at {path}:{line_number}")
            yield tuple(map(int, row))


def verify(marks_path, cover_path, residual_path):
    raw = marks_path.read_bytes()
    require(sha256(raw).hexdigest() == WITNESS_SHA256, "wrong H11 witness")
    a = list(map(int, raw.splitlines()))
    n = len(a)
    require(n == 2049 and a[0] == 0, "wrong origin or length")
    require(all(x < y for x, y in zip(a, a[1:])), "ruler is not strictly increasing")
    occupied = bytearray((2 * a[-1]) // 8 + 1)
    for j in range(n):
        for i in range(j + 1):
            index, bit = divmod(a[i] + a[j], 8)
            mask = 1 << bit
            require(not occupied[index] & mask, "input ruler has a sum collision")
            occupied[index] |= mask
    del occupied

    ratios = [Fraction(a[2**k], (k + 1) * 4**k) for k in range(12)]
    first_binding = 2 ** ratios.index(max(ratios))
    require(first_binding == 8 and max(ratios) == Fraction(149, 128), "unexpected critical rank")

    # gt[t] is the number of strictly positive shortenings that keep gap t positive.
    gt = [0] + [y - x - 1 for x, y in zip(a, a[1:])]
    first = {(t, s) for t in range(1, first_binding + 1) for s in range(1, gt[t] + 1)}

    def evaluate(t, s, q, h, i, j, u, v):
        require(0 <= i < j < n and 0 <= u < v < n, "invalid ordered endpoints")
        left, right = (j, u), (v, i)
        require(sorted(left) != sorted(right), "identical unordered pairs")

        def value(index):
            return a[index] - (s if index >= t else 0) - (h if index >= q else 0)

        require(value(j) + value(u) == value(v) + value(i), "false sum collision")
        return left, right

    witnesses = defaultdict(set)
    for t, s, i, j, u, v in rows(cover_path, COVER):
        require((t, s) in first, "illegal first shortening in cover")
        pairs = evaluate(t, s, n, 0, i, j, u, v)
        require(pairs not in witnesses[t, s], "duplicate cover row")
        witnesses[t, s].add(pairs)
    require(set(witnesses) == first, "missing first-gap cover")

    individual = defaultdict(set)
    for t, s, q, h, i, j, u, v in rows(residual_path, RESIDUAL):
        require((t, s) in first and t < q < n and 1 <= h <= gt[q], "illegal residual move")
        require(h not in individual[t, s, q], "duplicate residual move")
        evaluate(t, s, q, h, i, j, u, v)
        individual[t, s, q].add(h)

    covered, explicit, residual_cut_triples = 0, 0, 0
    for t, s in sorted(first):
        for q in range(t + 1, n):
            if not gt[q]:
                continue
            # A pair sum loses h for each summand at or beyond the second cut.
            # Matching multiplicities preserve this first-cut collision for every h.
            independent = any(
                (j >= q) + (u >= q) == (v >= q) + (i >= q)
                for (j, u), (v, i) in witnesses[t, s]
            )
            shifts = individual.pop((t, s, q), set())
            if independent:
                require(not shifts, "residual supplied for an already covered second cut")
                covered += gt[q]
            else:
                require(len(shifts) == gt[q], f"missing residual shifts at {(t, s, q)}")
                require(all(h in shifts for h in range(1, gt[q] + 1)), "residual range has a hole")
                residual_cut_triples += 1
                explicit += len(shifts)

    require(not individual, "unmatched residual cut")
    candidates = sum(gt[t] * sum(gt[t + 1:]) for t in range(1, first_binding + 1))
    require(candidates == covered + explicit, "move partition is incomplete")
    cover_count = sum(map(len, witnesses.values()))
    require(candidates == 16_979_676_983, "unexpected total for the frozen ruler")
    require(cover_count == 858 and explicit == 2572, "unexpected certificate dimensions")
    return {
        "witness_sha256": WITNESS_SHA256,
        "cover_sha256": sha256(cover_path.read_bytes()).hexdigest(),
        "residual_sha256": sha256(residual_path.read_bytes()).hexdigest(),
        "distinct_original_unordered_sums": n * (n + 1) // 2,
        "coefficient": str(max(ratios)),
        "first_binding_index": first_binding,
        "first_cut_and_shift_options": len(first),
        "cover_records": cover_count,
        "choices_covered_independently_of_second_shift": covered,
        "residual_cut_triples": residual_cut_triples,
        "explicit_residual_choices_verified": explicit,
        "all_positive_two_gap_shortenings_lowering_index_eight": candidates,
        "collision_free_choices": candidates - covered - explicit,
    }


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    paths = [Path(name) for name in sys.argv[1:]] or [
        directory / "h11.txt", directory / "h11-two-cut-cover.csv", directory / "h11-two-cut-residual.csv"
    ]
    if len(paths) != 3:
        raise SystemExit("usage: h11-two-cut-check.py [MARKS COVER RESIDUAL]")
    print(json.dumps(verify(*paths), indent=2))
