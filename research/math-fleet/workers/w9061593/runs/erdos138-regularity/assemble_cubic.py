#!/usr/bin/env python3
"""Assemble the cubic one-step proof for a registered finite-order child."""

import argparse
from pathlib import Path
import re


MODULES = """
Window Good TowerBudget OrderTwo Trimming CubicInverseCore CubicFreezing
CubicStraightening CubicGrid CubicRuns CubicAveraging CubicParameters
CubicReserves CubicTransport CubicTruncationScale CubicQuadratic CubicBlockOrbit
CubicUnique CubicSlotSums CubicScale CubicStructured CubicPhaseEstimate
CubicDensityCap CubicRunEstimate CubicClipped CubicRowAggregation CubicActualRow
CubicFinal
""".split()


def through_namespace(text, begin, end):
    start = text.index(begin)
    stop = text.index(end, start) + len(end)
    return text[start:stop]


def module_source(directory, name):
    text = (directory / f"{name}.lean").read_text()
    text = re.sub(r"^import [^\n]+\n", "", text, flags=re.MULTILINE)
    # The assembled proof has a single module docstring in HEADER.
    text = re.sub(r"^/-!", "/-", text, flags=re.MULTILINE)
    if name == "Good":
        text = text[:text.index("def Good (")] + "\nend E138Regularity\n"
    elif name == "TowerBudget":
        text = through_namespace(
            text, "namespace OMA.E138Regularity", "def initialLevel"
        ).removesuffix("def initialLevel") + "\nend OMA.E138Regularity\n"
    elif name == "OrderTwo":
        text = through_namespace(
            text, "namespace E138Regularity.OrderTwo", "end E138Regularity.OrderTwo"
        )
    elif name == "CubicAveraging":
        text = text[:text.index("/-- High absolute discrepancy")] + "\nend E138Regularity.Cubic\n"
    elif name == "CubicFinal":
        text = text[:text.index("/-- The all-colour regular progression")] + "\nend E138Regularity.Cubic\n"
    return f"section source_{name}\n\n{text.strip()}\n\nend source_{name}\n"


HEADER = """import OMAReductions.{module}
import Mathlib

/-!
# The quadratic inverse gives a density increment for k = 4 and k = 5

We adapt @MattGaiser's prime-cyclic Erdős 142 U³ inverse (upstream commit
6e92d75ddca5f61dba05e2c44e2b8cbd91941400, original Git object
80f2f25193726cdf398e95ab6cb5fcffce1a5ccb). The remark on original
formalization in the retained source refers to that prior contribution.
We specialize the previously formalized Erdős 138 phase-freezing argument
in merged PR #124769 to degree two. The host and density normalization are
from @Katsurado's Erdős 138 upper-variant reduction.

For each correlated cyclic progression we use Dirichlet approximation
to cut it into ordinary signed runs, freeze its quadratic phase, and use
the vanishing total signed discrepancy over all translates. The resulting
cell realizes the length and density bounds in an actual host interval.
-/
"""

WRAPPER = """
theorem OMA.solution : OMA.{module}.{hyp} := by
  classical
  intro k hk
  dsimp only
  intro M P floor reserve prime inside upper ψ
  dsimp only
  intro fail
  have pos : 0 < M :=
    lt_of_lt_of_le (by positivity : 0 < 2^500)
      ((le_max_left (2^500) (1024*k*2^k)).trans floor)
  obtain ⟨W,len,gain⟩ := E138Regularity.Cubic.cubic_step hk ψ prime pos inside reserve fail
  exact ⟨W.start,W.step,W.len,W.positive,W.fit,len,gain⟩
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--module", required=True,
                        help="Parent OMAReductions module, without the OMAReductions prefix")
    parser.add_argument("--hypothesis", required=True, help="Registered hypothesis, for example H4")
    args = parser.parse_args()
    if not re.fullmatch(r"R_[\w]+", args.module) or not re.fullmatch(r"H[1-9]", args.hypothesis):
        parser.error("Expecting a registered OMAReductions module and hypothesis")
    chunks = [module_source(args.sources, name) for name in MODULES]
    text = HEADER.format(module=args.module) + "\n" + "\n".join(chunks)
    text += WRAPPER.format(module=args.module, hyp=args.hypothesis)
    raw = text.encode()
    if len(raw) > 512 * 1024:
        raise ValueError(f"{len(raw)} bytes exceeds the submission limit")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(raw)
    print(f"{len(raw)} bytes in {args.output}")


if __name__ == "__main__":
    main()
