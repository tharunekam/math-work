"""Differentially check seam_distance.cc against all edits on eight small donors.

Run with Python 3.10+ and a C++20 compiler that supports unsigned __int128.
The temporary C++ build reads each fixture's bounds in place of loading the
production dyadic bounds. Its enumeration, pruning and final checks are the
original source. The reference enumerates every allowed set of bit toggles.
"""

import argparse
import itertools
import os
import re
import shlex
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path


HORIZON = 76
FIRST_ROW = 64


@dataclass(frozen=True)
class Fixture:
    points: tuple[int, ...]
    lower: tuple[int, ...]
    upper: tuple[int, ...]
    feasible: int


FIXTURES = (
    Fixture(
        (0, 1, 3, 7, 8, 14, 17, 21, 22, 23, 24, 27, 28, 30, 32, 34, 35, 41, 49, 55, 56, 59, 61, 63, 70, 72, 74),
        (9, 3, 8, 4, 3, 7, 8, 8, 6, 11, 2, 8, 0),
        (11, 4, 8, 4, 5, 8, 9, 8, 6, 12, 2, 8, 3), 0),
    Fixture(
        (0, 1, 2, 3, 4, 6, 8, 19, 21, 22, 23, 24, 25, 27, 28, 31, 33, 35, 37, 46, 47, 49, 50, 51, 56, 61, 63, 66, 68, 74),
        (8, 6, 8, 7, 12, 14, 15, 11, 12, 8, 16, 10, 2),
        (11, 9, 10, 9, 15, 15, 16, 13, 15, 9, 18, 11, 5), 1),
    Fixture(
        (0, 4, 6, 7, 10, 11, 12, 14, 16, 19, 21, 24, 26, 29, 30, 32, 35, 36, 37, 40, 46, 48, 49, 54, 56, 61, 63, 66, 70, 75),
        (9, 11, 12, 13, 9, 7, 16, 4, 13, 11, 6, 14, 3),
        (11, 14, 14, 16, 12, 10, 19, 6, 17, 14, 9, 18, 6), 6),
    Fixture(
        (0, 2, 3, 5, 6, 8, 9, 10, 15, 17, 19, 21, 22, 37, 43, 44, 45, 47, 48, 49, 54, 57, 62, 67, 72, 73, 75),
        (12, 9, 8, 10, 4, 8, 6, 4, 8, 5, 4, 10, 5),
        (15, 13, 13, 13, 9, 11, 11, 9, 11, 9, 8, 13, 6), 40),
    Fixture(
        (0, 2, 6, 7, 11, 13, 17, 24, 25, 26, 28, 29, 30, 32, 33, 36, 37, 40, 41, 49, 51, 53, 54, 55, 57, 58, 59, 60, 62, 65, 68, 75),
        (15, 16, 19, 9, 14, 12, 13, 9, 9, 12, 8, 12, 0),
        (15, 18, 19, 10, 14, 12, 14, 10, 9, 12, 9, 12, 3), 0),
    Fixture(
        (0, 2, 3, 4, 5, 6, 9, 12, 13, 14, 19, 20, 21, 23, 25, 31, 32, 33, 34, 35, 40, 41, 43, 46, 47, 51, 52, 59, 62, 66),
        (15, 16, 18, 10, 11, 6, 5, 14, 14, 8, 9, 12, 2),
        (16, 17, 20, 11, 14, 7, 8, 15, 15, 9, 11, 13, 5), 0),
    Fixture(
        (0, 4, 5, 8, 10, 12, 16, 22, 23, 24, 25, 28, 34, 35, 39, 45, 46, 48, 50, 55, 56, 57, 61, 64, 66, 68, 70, 74, 75),
        (6, 6, 8, 8, 11, 11, 11, 10, 10, 14, 12, 6, 3),
        (10, 8, 10, 10, 13, 14, 13, 12, 12, 16, 16, 8, 6), 4),
    # Includes feasible repairs with extra donor deletions or with H required.
    Fixture(
        (0, 3, 4, 10, 11, 17, 18, 24, 25, 50, 51, 57, 58, 64, 65, 71, 72),
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 2),
        (90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 90, 5), 59696),
)

PRODUCTION_BOUNDS = """    for (int n = 64; n <= horizon; ++n) {
        min_count[n] = lower_bound_for_row(n);
        int upper = 4 * (std::bit_width(static_cast<unsigned>(n+1))-1) - min_count[n];
        max_count[n] = upper;
        if (n < horizon && (rows[n] < min_count[n] || rows[n] > upper)) return 2;
        if (n == horizon && rows[n] != upper + 8) return 2;
    }"""

FIXTURE_BOUNDS = """    for (int n = 64; n <= horizon; ++n) {
        if (!(std::cin >> min_count[n] >> max_count[n])) return 1;
    }"""


def build(source, directory):
    original = source.read_text()
    if original.count(PRODUCTION_BOUNDS) != 1:
        raise ValueError("could not identify the production row-bound block uniquely")
    temporary_source = directory / "fixture_search.cc"
    temporary_source.write_text(original.replace(PRODUCTION_BOUNDS, FIXTURE_BOUNDS))
    binary = directory / "fixture_search"
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    subprocess.run([*compiler, "-O2", "-std=c++20", str(temporary_source), "-o", str(binary)], check=True)
    return binary


def optimized_count(binary, fixture, *args):
    data = [HORIZON, len(fixture.points), *fixture.points]
    for lower, upper in zip(fixture.lower, fixture.upper, strict=True):
        data.extend((lower, upper))
    output = subprocess.run([str(binary), *args], input=" ".join(map(str, data)), text=True,
                            stdout=subprocess.PIPE, check=True).stdout
    summary = output.splitlines()[-1]
    match = re.fullmatch(r"deletion_sets 16 .* feasible ([0-9]+)", summary)
    if match is None:
        raise ValueError(f"unexpected optimized summary: {summary}")
    return int(match[1])


def masks(points):
    return sum(1 << a for a in points), sum(1 << (HORIZON - a) for a in points)


def exhaustive(fixture, flips):
    donor, reflected = masks(fixture.points)
    pairs = [(a, HORIZON - a) for a in fixture.points
             if 2 * a < HORIZON and HORIZON - a in fixture.points]
    if len(pairs) != 4 or HORIZON // 2 in fixture.points:
        raise ValueError("fixture needs exactly four off-diagonal pairs")
    rows = [(HORIZON - n, fixture.lower[n - FIRST_ROW], fixture.upper[n - FIRST_ROW])
            for n in range(FIRST_ROW, HORIZON)]
    last_low, last_high = fixture.lower[-1], fixture.upper[-1]
    tested = feasible = needs_horizon = extra_removals = 0
    for endpoints in itertools.product(*pairs):
        forced, forced_reflected = masks(endpoints)
        base, base_reflected = donor ^ forced, reflected ^ forced_reflected
        for flip, flip_reflected in flips:
            if forced & flip:
                continue
            tested += 1
            occupied, reverse = base ^ flip, base_reflected ^ flip_reflected
            # At bit a, reverse >> (H-n) tests membership of n-a.
            for shift, low, high in rows:
                if not low <= (occupied & (reverse >> shift)).bit_count() <= high:
                    break
            else:
                seam = (occupied & reverse).bit_count()
                if not last_low <= seam <= last_high:
                    if not occupied & 1 or not last_low <= seam + 2 <= last_high:
                        continue
                    needs_horizon += 1
                feasible += 1
                extra_removals += bool(donor & flip)
    return tested, feasible, needs_horizon, extra_removals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path,
                        default=Path(__file__).resolve().with_name("seam_distance.cc"))
    args = parser.parse_args()
    flips = [masks(points) for size in range(4)
             for points in itertools.combinations(range(HORIZON), size)]
    totals = [0, 0, 0, 0]
    with tempfile.TemporaryDirectory() as temporary:
        binary = build(args.source, Path(temporary))
        for index, fixture in enumerate(FIXTURES, start=1):
            if len(fixture.lower) != HORIZON - FIRST_ROW + 1:
                raise ValueError(f"wrong number of bounds in fixture {index}")
            result = exhaustive(fixture, flips)
            counted = optimized_count(binary, fixture)
            if result[0] != 996304 or counted != result[1] or counted != fixture.feasible:
                raise ValueError(f"fixture {index}: exhaustive {result}, optimized {counted}, expected {fixture.feasible}")
            totals = [x + y for x, y in zip(totals, result, strict=True)]
            print(f"fixture {index}: tested {result[0]}, feasible {counted}, "
                  f"horizon required {result[2]}, extra donor deletions {result[3]}", flush=True)
    if totals != [7970432, 59747, 39863, 5856]:
        raise ValueError(f"unexpected totals: {totals}")
    print(f"8 fixtures passed: tested {totals[0]}, feasible {totals[1]}, "
          f"horizon required {totals[2]}, extra donor deletions {totals[3]}, exit 0")


if __name__ == "__main__":
    main()
