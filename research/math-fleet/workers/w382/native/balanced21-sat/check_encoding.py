"""Exhaustively check small physical boards with the explicit threshold assignment."""

from pathlib import Path
import hashlib
import json
from prepare import formula, half_formula

ROOT = Path(__file__).resolve().parent


def free(word, width):
    return all(not (word & (word >> step) & (word >> (2 * step)) &
                   (word >> (3 * step))) for step in range(1, (width - 1) // 3 + 1))


def half_assignment(word, width, minimum):
    values = [False] + [bool(word & (1 << index)) for index in range(width)]
    used = 0
    for length in range(1, width + 1):
        used += values[length]
        values.extend(used >= threshold for threshold in range(1, min(length, minimum) + 1))
    return values


def satisfies(clauses, values):
    return all(any(values[abs(literal)] == (literal > 0) for literal in clause)
               for clause in clauses)


half_cases = 0
for width in range(1, 9):
    for minimum in range(1, width + 1):
        variables, clauses = half_formula(width, minimum, ())
        for word in range(1 << width):
            values = half_assignment(word, width, minimum)
            assert len(values) == variables + 1
            assert satisfies(clauses, values) == (free(word, width) and word.bit_count() >= minimum)
            half_cases += 1

board_cases = 0
for width in range(1, 6):
    for minimum in range(1, width + 1):
        variables, clauses, _ = formula(width, minimum)
        half_variables, _ = half_formula(width, minimum, ())
        for word in range(1 << (2 * width)):
            left_word = word & ((1 << width) - 1)
            right_word = word >> width
            left = half_assignment(left_word, width, minimum)
            right = half_assignment(right_word, width, minimum)
            values = [False] + left[1:width + 1] + right[1:width + 1] + left[width + 1:] + right[width + 1:]
            assert len(values) == variables + 1
            expected = (free(word, 2 * width) and left_word.bit_count() >= minimum and
                        right_word.bit_count() >= minimum)
            assert satisfies(clauses, values) == expected
            board_cases += 1

report = {"status": "PASS", "half_assignments": half_cases, "balanced_assignments": board_cases,
          "scope": "Native regression checks of the CNF encoding on all small boards.",
          "formal_certificate": False,
          "sources": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                      for name in ["prepare.py", "cardinality-encoder.py", "check_encoding.py"]}}
(ROOT / "encoding-check.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report))
