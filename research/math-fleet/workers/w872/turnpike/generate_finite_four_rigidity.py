"""Recreate and validate the exact integer certificates in W872FiniteFourRigidity.

Run with no arguments to verify the installed Lean certificate, or use
--emit to print its generated declarations. Only the standard library is used.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from verify_bose_insertions import bose


SOURCE = Path(__file__).resolve().parents[1] / "lean" / "W872FiniteFourRigidity.lean"
BEGIN = "-- BEGIN GENERATED Q19 CERTIFICATE"
END = "-- END GENERATED Q19 CERTIFICATE"


def relation_basis(marks):
    grouped = defaultdict(list)
    for face in combinations(range(len(marks)), 4):
        grouped[sum(marks[i] for i in face)].append(face)
    seeds = [pair for _, faces in sorted(grouped.items()) for pair in combinations(faces, 2)]
    assert len(seeds) == 272
    rank = len(marks) - 2
    pivots = {}
    rows = []
    faces = []

    def eliminate(vector):
        residual = list(map(Fraction, vector))
        coefficients = [Fraction(0)] * rank
        for pivot, (basis_vector, expansion) in sorted(pivots.items()):
            factor = residual[pivot]
            if factor:
                residual = [u-factor*v for u, v in zip(residual, basis_vector)]
                coefficients = [u+factor*v for u, v in zip(coefficients, expansion)]
        return residual, coefficients

    for left, right in seeds:
        assert not set(left).intersection(right)
        row = [int(i in left) - int(i in right) for i in range(len(marks))]
        residual, coefficients = eliminate(row)
        if not any(residual):
            continue
        pivot = next(i for i, value in enumerate(residual) if value)
        scale = residual[pivot]
        coefficients[len(rows)] -= 1
        pivots[pivot] = ([x/scale for x in residual], [-x/scale for x in coefficients])
        rows.append(row)
        faces.append((left, right))
        if len(rows) == rank:
            break
    assert len(rows) == rank == 17
    return faces, rows, eliminate


def lean_source():
    marks, *_ = bose(19)
    faces, rows, eliminate = relation_basis(marks)
    slope = [int(x in (1505, 5892)) - int(x in (600, 6796)) for x in marks]
    assert sum(slope) == 0 and sum(s*x for s, x in zip(slope, marks)) == 1
    source = [BEGIN, "", "/-- The nineteen ordinary cubic Bose–Chowla representatives at q = 19. -/",
              "def marks19 : Finset ℤ :=", "  {" + ", ".join(map(str, marks)) + "}", "",
              "set_option maxHeartbeats 2000000 in",
              "/-- Every simple four-sum-preserving map on these labels is integer-affine. -/",
              "theorem affine_of_preserves_simple_four {f : ℤ → ℤ}",
              "    (hf : PreservesSimpleFour marks19 f) :",
              "    ∃ k b : ℤ, ∀ a ∈ marks19, f a = k*a+b := by"]
    for j, (left, right) in enumerate(faces):
        labels = " ".join(str(marks[i]) for i in left+right)
        source.append(f"  have r{j:02} := seed_equation hf {labels} (by decide)")
    source += ["  let k := f 1505 + f 5892 - f 600 - f 6796",
               "  let b := f 600 - k*600", "  refine ⟨k, b, ?_⟩", "  intro a ha",
               "  simp only [marks19, Finset.mem_insert, Finset.mem_singleton] at ha",
               "  rcases ha with " + " | ".join(["rfl"]*len(marks))]
    for i, x in enumerate(marks):
        target = [int(i == j)-int(j == 0)-(x-marks[0])*slope[j] for j in range(len(marks))]
        residual, coefficients = eliminate(target)
        assert not any(residual) and all(c.denominator == 1 for c in coefficients)
        weights = list(map(int, coefficients))
        # Check the final identities directly in Z^19, independently of the pivots.
        assert [sum(w*r[j] for w, r in zip(weights, rows)) for j in range(len(marks))] == target
        if not any(weights):
            source += ["  · dsimp only [b]", "    ring"]
            continue
        terms = []
        for j, w in enumerate(weights):
            if w:
                terms.append(f"{w} * r{j:02}" if w > 0 else f"({w}) * r{j:02}")
        source += ["  · dsimp only [b, k]", "    linear_combination"]
        for start in range(0, len(terms), 4):
            line = " + ".join(terms[start:start+4])
            source.append("      " + line + (" +" if start+4 < len(terms) else ""))
    return "\n".join([*source, "", END])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    generated = lean_source()
    if args.emit:
        print(generated)
    else:
        lean = SOURCE.read_text()
        assert lean.count(BEGIN) == lean.count(END) == 1
        assert lean[lean.index(BEGIN):lean.index(END)+len(END)] == generated
        print("19 canonical labels; 272 simple seeds; 17 independent rows; "
              "19 exact integer coefficient identities; generated Lean block matches")
