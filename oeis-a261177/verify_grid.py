#!/usr/bin/env python3
"""Independently check the published Delacorte grid and its Lean transcription."""

import argparse
import hashlib
import json
import math
import re
from pathlib import Path


def totient(n):
    return sum(math.gcd(n, k) == 1 for k in range(1, n + 1))


def verify(grid_path, proof_path):
    grid_bytes = grid_path.read_bytes()
    grid = json.loads(grid_bytes)
    assert len(grid) == 20 and all(len(row) == 20 for row in grid)
    flat = [value for row in grid for value in row]
    assert sorted(flat) == list(range(1, 401))
    cells = [(i, j, grid[i][j]) for i in range(20) for j in range(20)]

    ordered_sum = sum(
        math.gcd(a, b) * ((i - k) ** 2 + (j - l) ** 2)
        for i, j, a in cells
        for k, l, b in cells
    )
    unordered_sum = sum(
        math.gcd(a, b) * ((i - k) ** 2 + (j - l) ** 2)
        for index, (i, j, a) in enumerate(cells)
        for k, l, b in cells[index + 1 :]
    )
    # Independent grouping: gcd(a,b) = sum_{d|a,d|b} phi(d).
    grouped_sum = 0
    for d in range(1, 401):
        selected = [(i, j) for i, j, a in cells if a % d == 0]
        coordinate_sum = sum(i for i, _ in selected) ** 2 + sum(
            j for _, j in selected
        ) ** 2
        squared_norm_sum = sum(i * i + j * j for i, j in selected)
        grouped_sum += totient(d) * (
            len(selected) * squared_norm_sum - coordinate_sum
        )
    assert ordered_sum == 2 * unordered_sum
    assert unordered_sum == grouped_sum == 51_095_165

    proof_bytes = proof_path.read_bytes()
    proof = proof_bytes.decode()
    arrays = []
    for name in ("labels", "positions"):
        match = re.search(
            rf"private def {name}\s*:.*?:=\s*#\[(.*?)\]", proof, re.S
        )
        assert match is not None, name
        arrays.append([int(value) for value in re.findall(r"\d+", match[1])])
    labels, positions = arrays
    assert labels == [value - 1 for value in flat]
    assert len(positions) == 400
    assert all(positions[labels[i]] == i for i in range(400))

    return {
        "target": "oeis-a261177.R1.H2",
        "source": "https://dxdy.ru/post1225429.html#p1225429",
        "construction_credit": "Markus Sigg, 30 November 2015",
        "scope": "Known witness formalization; lower bound only, not optimality",
        "dimensions": [20, 20],
        "labels": 400,
        "label_range": [1, 400],
        "all_labels_distinct": True,
        "ordered_pair_sum": ordered_sum,
        "unordered_pair_score": unordered_sum,
        "totient_grouped_score": grouped_sum,
        "lean_grid_matches_source_grid": True,
        "all_inverse_entries_correct": True,
        "grid_sha256": hashlib.sha256(grid_bytes).hexdigest(),
        "proof_sha256": hashlib.sha256(proof_bytes).hexdigest(),
        "kernel_verification": "Separate official checker receipt required",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(verify(args.grid, args.proof), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    print(result, end="")
