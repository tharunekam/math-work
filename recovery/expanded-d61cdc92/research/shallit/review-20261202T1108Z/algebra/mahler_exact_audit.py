#!/usr/bin/env python3
"""Replay the exact finite algebra behind the indicator-independence audit.

This is an audit of an existing helper, not a Hankel counterexample search.
The unbounded minimal-degree argument is given in mahler_review.md.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


def main():
    morphism = {1: (1, 2), 2: (2, 3), 3: (1, 4), 4: (3, 2)}
    prefix = [1]
    for _ in range(6):
        prefix = [letter for parent in prefix for letter in morphism[parent]]
    z = sp.symbols("z")
    matrix = sp.Matrix([[1, 0, 1, 0], [z, 1, 0, z],
                        [0, z, 0, 1], [0, 0, z, 0]])
    coefficients = sp.Matrix([
        [int(prefix[n] == letter) for letter in range(1, 5)]
        + [int(n > 0 and prefix[n-1] == letter) for letter in range(1, 5)]
        for n in range(32)
    ])
    _, pivot_rows = coefficients.T.rref()
    minor = coefficients[list(pivot_rows), :]
    assert sp.expand(matrix.det() - z * (z*z - 1)) == 0
    assert coefficients.rank() == 8
    assert minor.det() != 0
    source = Path('/tmp/shallit-8d35-compute/mahler_pencil.md')
    result = {
        "morphism_matrix_determinant": str(sp.factor(matrix.det())),
        "coefficient_prefix_length": 32,
        "coefficient_matrix_shape": list(coefficients.shape),
        "coefficient_matrix_rank": int(coefficients.rank()),
        "selected_coefficient_rows": list(pivot_rows),
        "nonzero_minor": int(minor.det()),
        "minor_matrix": [[int(x) for x in row] for row in minor.tolist()],
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "scope": "Exact algebra audit only; not scalar Hankel nonvanishing.",
    }
    output = Path(__file__).with_name("mahler_exact_audit.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
