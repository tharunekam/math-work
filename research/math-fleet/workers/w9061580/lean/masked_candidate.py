"""Replace numerical pivot reconstruction and powers of two with direct bit operations."""

import argparse
from pathlib import Path


def transform(source):
    clauses = (Path(__file__).parent / "SinglePivot.lean.inc").read_text()
    a = source.index("/-- Table of discrete logarithms")
    b = source.index("def taut : Clause", a)
    result = source[:a] + clauses + "\n" + source[b:]
    result = result.replace("if s then ⟨2^i, 0⟩ else ⟨0, 2^i⟩", "if s then ⟨1 <<< i, 0⟩ else ⟨0, 1 <<< i⟩")
    result = result.replace("by simp [literal], hs", "by simp [literal, Nat.shiftLeft_eq], hs")
    if result.startswith("prelude\n"):
        result = result.replace("prelude\n", "prelude\nimport Init.Data.Nat.Power2.Lemmas\n", 1)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    a = parser.parse_args()
    result = transform(a.input.read_text())
    a.output.write_text(result)
    print(len(result.encode()), a.output)
