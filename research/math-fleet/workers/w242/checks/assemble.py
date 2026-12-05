"""Build the registered tetrahedron proof from the independently checked modules."""

import argparse
from pathlib import Path


WORKER = Path(__file__).resolve().parents[1]
TARGET = WORKER / "proofs/wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1.H1.lean"
MODULES = (
    "RayPerimeter",
    "PlanarSectors",
    "RelativeInterior",
    "TriangleInterior",
    "FacetNonoverlap",
    "FacetClassification",
    "Hinges",
    "FacetPlacement",
    "BasePlacement",
    "CyclicSides",
    "NetDisjoint",
    "TetrahedronPlacements",
    "DualNet",
    "TetrahedronNet",
)
HEADER = """import OMAReductions.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1
import Mathlib

/-!
An edge unfolding of an arbitrary tetrahedron. Keep the three edges of one base facet as
hinges and unfold the remaining facets onto the exterior sides of those edges. At each
base vertex the three spatial rays have total pairwise angle at most a full turn, so the
two open side sectors cannot meet. The original statement is credited to @Dugongue.
-/

"""
CONCLUSION = """/-- The tetrahedral case in the registered reduction of Shephard's problem. -/
theorem OMA.solution : OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1.H1 :=
  DurerFleet.tetrahedron_unfolds
"""


def assemble():
    blocks = []
    completed = set()
    for mod in MODULES:
        lines = (WORKER / "lemmas" / f"{mod}.lean").read_text(encoding="utf-8").splitlines()
        for index, line in enumerate(lines):
            if not line.startswith("import "):
                break
            dependency = line.removeprefix("import ").strip()
            if dependency in MODULES and dependency not in completed:
                raise ValueError(f"{mod} imports {dependency} before it is defined")
        else:
            raise ValueError(f"Empty proof module: {mod}")
        blocks.append((mod, "\n".join(lines[index:]).strip()))
        completed.add(mod)
    return HEADER + "\n\n".join(body for _, body in blocks) + "\n\n" + CONCLUSION, blocks


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--check", action="store_true", help="verify byte equality with the committed proof")
    parser.add_argument("--lines", action="store_true", help="show where each module starts in the combined proof")
    args = parser.parse_args()
    result, blocks = assemble()
    if args.lines:
        line = HEADER.count("\n") + 1
        for mod, body in blocks:
            print(f"{line:5}  {mod}")
            line += body.count("\n") + 2
    if args.check:
        if TARGET.read_bytes() != result.encode("utf-8"):
            raise SystemExit("Committed proof differs from the worker modules")
    else:
        TARGET.write_bytes(result.encode("utf-8"))


if __name__ == "__main__":
    main()
