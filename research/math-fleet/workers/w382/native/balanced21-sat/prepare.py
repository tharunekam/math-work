"""Reproduce the physical balanced-half CNF with the archived threshold encoder."""

from pathlib import Path
import hashlib
import json
import runpy

ROOT = Path(__file__).resolve().parent
ENCODER = ROOT / "cardinality-encoder.py"
half_formula = runpy.run_path(str(ENCODER))["formula"]


def formula(half_width, minimum):
    if not 1 <= minimum <= half_width:
        raise ValueError("the threshold must be within the half interval")
    half_variables, half_clauses = half_formula(half_width, minimum, ())

    def translate(literal, right):
        variable = abs(literal)
        if variable <= half_width:
            variable += half_width if right else 0
        else:
            variable += half_variables if right else half_width
        return variable if literal > 0 else -variable

    clauses = [
        [translate(literal, right) for literal in clause]
        for right in [False, True]
        for clause in half_clauses
    ]
    crossings = []
    width = 2 * half_width
    for step in range(1, (width - 1) // 3 + 1):
        for start in range(width - 3 * step):
            if start < half_width <= start + 3 * step:
                clauses.append([-(start + 1 + index * step) for index in range(4)])
                crossings.append((start, step))
    return 2 * half_variables, clauses, crossings


def dimacs(variables, clauses):
    header = f"p cnf {variables} {len(clauses)}\n"
    return header + "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)


if __name__ == "__main__":
    variables, clauses, crossings = formula(45, 21)
    output = ROOT / "balanced42.cnf"
    generated = dimacs(variables, clauses).encode()
    expected = "08c63872cd6062fbc4295f8e80c83fb8f080bc14b403098e65776bf61dc5d35f"
    if hashlib.sha256(generated).hexdigest() != expected:
        raise RuntimeError("the regenerated formula differs from the original calibration")
    output.write_bytes(generated)
    print(json.dumps({"variables": variables, "clauses": len(clauses),
                      "crossing_rows": len(crossings), "cnf_sha256": expected}))
