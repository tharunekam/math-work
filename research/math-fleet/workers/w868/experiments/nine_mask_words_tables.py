#!/usr/bin/env python3
"""Reproduce and bind the two finite tables in NineMaskWords.lean.

The tables are not trusted inputs: coordinate_bit and fastCost_eq check
their full finite meanings in Lean. This script records their provenance
and detects edits to either table before certification.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    source = args.source.read_text()
    coordinates = [sum(1 << s for s in range(512) if (s >> v) & 1)
                   for v in range(9)]
    costs = sum(s.bit_count() << (4 * s) for s in range(512))
    expected_coordinate = "def coordinates : Array Nat := #[" + ",".join(map(str, coordinates)) + "]"
    expected_cost = "def packedCosts : Nat := " + str(costs)
    coordinate_line = re.findall(r"^def coordinates : Array Nat := .*", source, re.M)
    cost_line = re.findall(r"^def packedCosts : Nat := .*", source, re.M)
    if coordinate_line != [expected_coordinate] or cost_line != [expected_cost]:
        raise ValueError("The Lean source's exact finite table constants differ from regeneration")
    result = {
        "source": str(args.source),
        "source_sha256": hashlib.sha256(args.source.read_bytes()).hexdigest(),
        "generator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "coordinate_table": {"vertices": 9, "masks": 512, "bits_per_word": 512},
        "cost_table": {"masks": 512, "bits_per_cost": 4, "maximum_cost": 9},
        "checks": "Exact generated coordinate and cost declaration lines match",
        "trusted_scope": "None; the Lean theorems check every table entry",
    }
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
