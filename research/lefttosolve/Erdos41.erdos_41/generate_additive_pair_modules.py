#!/usr/bin/env python3
"""Recreate guarded Lean pair-table modules for the 694-bin additive test."""
from __future__ import annotations

import argparse
import json
from math import isqrt
from pathlib import Path


def balanced_lookup(first: int, past: int) -> str:
    if past == first + 1:
        return f"row{first}"
    middle = (first + past) // 2
    return (
        f"if j<{middle} then {balanced_lookup(first, middle)}"
        f" else {balanced_lookup(middle, past)}"
    )


def physical_level(cuts: list[int], value: int) -> int:
    lower, upper = 0, len(cuts)
    if cuts[0] < value:
        raise ValueError("pair sum exceeds the highest physical cut")
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if cuts[middle] >= value:
            lower = middle
        else:
            upper = middle
    return lower


def modules(data: dict) -> dict[str, str]:
    bins = data["bins"]
    total = max(bins, len(data["testEndpoints"]) - 1)
    top = 1 << data["topExponent"]
    delta = int(data["rankOffset"])
    mantissas = list(map(int, data["rankMantissas"]))
    ranks = [
        max(0, ((top + delta) * mantissas[j % data["m"]]
                >> (data["rankPrecision"] + j // data["m"])) - delta)
        if j < bins else 0
        for j in range(total + 1)
    ]
    caps = [(rank + delta) ** 3 for rank in ranks]
    cuts = [caps[a] + caps[b] for a, b in data["testEndpoints"]]
    heights = list(map(int, data["G"]))
    cuts += [cuts[-1]] * (total + 1 - len(cuts))
    heights += [heights[-1]] * (total + 1 - len(heights))
    charges = list(map(int, data["charge"])) + [0] * (total - bins)
    level_bits = total.bit_length()
    width = level_bits + isqrt(4 * max(charges)).bit_length()
    rows, signal = [], 0
    for i in range(total):
        word = 0
        for j in range(i + 1):
            level = physical_level(cuts, caps[i] + caps[j])
            v = isqrt(2 * (charges[i] + charges[j]))
            word |= ((v << level_bits) + level) << (width * j)
            signal += ((1 if i == j else 2) * (ranks[i] - ranks[i + 1])
                       * (ranks[j] - ranks[j + 1]) * v * heights[level])
        rows.append(word)
    if signal != int(data["receipt"]["signal"]):
        raise ValueError("integer signal does not match the independent certificate")

    out = {}
    for first in range(0, total, 56):
        past = min(total, first + 56)
        name = f"AdditiveGrid1000Pairs{first:03}"
        lines = ["module", "prelude", "public import Init.Notation", "@[expose] public section",
                 f"namespace Erdos41.{name}"]
        lines += [f"def row{i} : Nat := 0x{rows[i]:x}" for i in range(first, past)]
        lines += [f"def read (j : Nat) := {balanced_lookup(first, past)}",
                  f"end Erdos41.{name}"]
        out[f"{name}.lean"] = "\n".join(lines) + "\n"
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = modules(json.loads(args.certificate.read_text()))
    for filename, contents in outputs.items():
        path = args.directory / filename
        if args.check:
            if path.read_text() != contents:
                raise ValueError(f"generated Lean source mismatch in {filename}")
        else:
            path.write_text(contents)
    print(f"{len(outputs)} table modules {'checked' if args.check else 'written'}")


if __name__ == "__main__":
    main()
