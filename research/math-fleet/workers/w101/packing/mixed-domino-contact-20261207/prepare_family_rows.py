"""Prepare bounded C++ family-search rows from independently verified sources."""
import argparse
import json
from math import isqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
read_masks = run_path(str(HERE / "portable_census.py"))["read_masks"]
helpers = run_path(str(HERE / "verify_partial_families.py"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--limit", type=int, default=160, choices=range(1, 161))
    args = parser.parse_args()
    known = read_masks()
    candidates = set()
    for path in args.files:
        for row in helpers["input_boards"](path):
            if int(row[0], 16).bit_length() <= args.limit:
                candidates.add(helpers["VERIFY"](row)[0])
    new = candidates - known
    lookup = helpers["tables"](args.limit)
    included = 0
    with args.output.open("w") as output:
        for mask in sorted(known | new):
            if mask.bit_length() > args.limit:
                continue
            side = helpers["square_side"](mask, lookup)
            print(format(mask, "x"), side, int(mask in new), file=output)
            included += 1
    print(json.dumps(dict(eligible=included, new=len(new), limit=args.limit)))


if __name__ == "__main__":
    main()
