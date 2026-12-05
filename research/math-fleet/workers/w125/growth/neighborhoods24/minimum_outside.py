"""Compute the least decimal difference for a triangular input in the complement of the archive."""
import json
import math
import argparse
from heapq import heappop, heappush
from pathlib import Path

HERE = Path(__file__).resolve().parent


def triangle(n):
    return n * (n + 1) // 2


def floor_index(x):
    return (math.isqrt(8 * x + 1) - 1) // 2


def ceiling_index(x):
    return 1 + floor_index(x - 1)


def difference(x):
    digits = str(x)
    return int("".join(str(abs(int(a) - int(b))) for a, b in zip(digits, digits[1:])))


def remaining(windows):
    first = ceiling_index(10**23)
    last = floor_index(10**24 - 1)
    cursor = first
    gaps = []
    for low, high in sorted(windows):
        low = max(low, first)
        high = min(high, last)
        if high < low or high < cursor:
            continue
        if low > cursor:
            gaps.append((cursor, low - 1))
        cursor = high + 1
    if cursor <= last:
        gaps.append((cursor, last))
    return gaps


def minimum_outside(gaps):
    best = min((difference(triangle(n)), n) for a, b in gaps for n in (a, b))
    queue = []
    for low, high in gaps:
        for first in range(1, 10):
            width = 10**23
            a = max(low, ceiling_index(first * width))
            b = min(high, floor_index((first + 1) * width - 1))
            if a <= b:
                heappush(queue, (0, first, width, first, a, b))

    prefixes = direct = 0
    while queue:
        bound, prefix, width, previous, low, high = heappop(queue)
        if bound >= best[0]:
            break
        prefixes += 1
        if high - low <= 1500:
            direct += high - low + 1
            for n in range(low, high + 1):
                best = min(best, (difference(triangle(n)), n))
            continue

        next_width = width // 10
        for digit in range(10):
            next_prefix = 10 * prefix + digit
            next_bound = bound + abs(previous - digit) * next_width
            if next_bound >= best[0]:
                continue
            a = max(low, ceiling_index(next_prefix * next_width))
            b = min(high, floor_index((next_prefix + 1) * next_width - 1))
            if a <= b:
                heappush(queue, (next_bound, next_prefix, next_width, digit, a, b))
    return best, prefixes, direct


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--prefix", type=Path, help="Merge a separately archived input-prefix census")
    args = cli.parse_args()
    previous = json.loads((HERE.parent / "repdigit-neighborhoods" / "coverage.json").read_bytes())
    current = json.loads((HERE / "coverage.json").read_bytes())
    windows = previous["inclusive_disjoint_windows"] + current["inclusive_disjoint_windows"]
    if args.prefix is not None:
        prefix = json.loads(args.prefix.read_bytes())
        windows.extend({"interval": row["inclusive_indices"], "hits": row["hits"]}
                       for row in prefix["new_intervals"])
    gaps = remaining([tuple(map(int, row["interval"])) for row in windows])
    (value, n), prefixes, direct = minimum_outside(gaps)
    exact_hits = [list(map(int, hit)) for row in windows for hit in row["hits"]
                  if 10**23 <= int(hit[1]) < 10**24]
    threshold = min([value] + [hit[-1] for hit in exact_hits])
    output_index = ceiling_index(threshold)
    print("Remaining input-index intervals:", len(gaps))
    print("Checked prefixes and direct values:", prefixes, direct)
    print("Exact complemented-domain minimum D(T(n)) and attaining input index:", value, n)
    print("Every 24-digit A087597 member has output index at least", output_index,
          "and output triangle at least", triangle(output_index))
