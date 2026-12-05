"""Compare the eight-edit run with independent exhaustive bit flips on eight fixtures."""
import argparse
import math
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from check_seam_distance import FIXTURES, HORIZON, build, optimized_count


def main():
    directory = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?", default=directory / "seam_distance.cc")
    args = parser.parse_args()
    totals = [0] * 5
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        optimized = build(args.source, scratch)
        reference = scratch / "fixture_reference"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run([*compiler, "-O3", "-std=c++20", str(directory / "fixture_radius8_reference.cc"),
                        "-o", str(reference)], check=True)
        for index, f in enumerate(FIXTURES, 1):
            data = [HORIZON, len(f.points), *f.points]
            for low, high in zip(f.lower, f.upper, strict=True):
                data.extend((low, high))
            result = subprocess.run([str(reference)], input=" ".join(map(str, data)), text=True,
                                    capture_output=True, check=True)
            values = list(map(int, result.stdout.split()))
            tested, feasible, needs_h, extra, full_radius = values
            # Each seam deletion pattern leaves 72 points available to toggle.
            # Four simultaneous insertions belong to the other radius-eight case.
            counted = 16 * (sum(math.comb(HORIZON - 4, j) for j in range(5))
                            - math.comb(HORIZON - len(f.points), 4))
            optimized_feasible = optimized_count(optimized, f, "--radius-eight")
            if tested != counted or feasible != optimized_feasible or feasible != f.feasible + full_radius:
                raise ValueError(f"fixture {index}: reference {values}, expected tests {counted}, "
                                 f"optimized feasible {optimized_feasible}, prior radius {f.feasible}")
            totals = [x + y for x, y in zip(totals, values, strict=True)]
            print(f"fixture {index}: tested {tested}, feasible {feasible}, H required {needs_h}, "
                  f"extra deletion {extra}, full radius {full_radius}", flush=True)
    print(f"8 fixtures passed: tested {totals[0]}, feasible {totals[1]}, H required {totals[2]}, "
          f"extra deletion {totals[3]}, full radius {totals[4]}, exit 0")


if __name__ == "__main__":
    main()
