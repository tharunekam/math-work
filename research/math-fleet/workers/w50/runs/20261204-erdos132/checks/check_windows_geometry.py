"""Grade the portable arithmetic first, then the exact physical theorems on native Windows."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import check_popular_circumcenters as checker


PURE = [
    "finite/HorizontalRuler",
    "finite/ReciprocalSampling",
    "finite/PlanarGram",
    "finite/IndependentDistanceClique",
    "finite/CriticalRankArithmetic",
    "finite/CapCubeArithmetic",
    "finite/GramSpecialization",
    "finite/GramOddResidues",
    "finite/PrimitiveGramGaps",
    "finite/FiveGramSpecialization",
    "incidence/TwoAnchorAlgebraic",
    "finite/GeneratedSubfieldRank",
    "finite/CircumcenterFieldLinear",
    "finite/CircumcenterPeeling",
    "finite/PopularCenterBudget",
]
PHYSICAL = [
    "finite/HorizontalRuler",
    "finite/ReciprocalSampling",
    "finite/PlanarGram",
    "finite/IndependentDistanceClique",
    "finite/CriticalRankArithmetic",
    "finite/CapCubeArithmetic",
    "finite/GramSpecialization",
    "finite/GramOddResidues",
    "finite/PrimitiveGramGaps",
    "finite/FiveGramSpecialization",
    "incidence/TwoAnchorAlgebraic",
    "finite/GeneratedSubfieldRank",
    "finite/CircumcenterFieldLinear",
    "finite/CircumcenterPeeling",
    "finite/PopularCenterBudget",
    "finite/CircumcenterChordDeterminant",
    "incidence/IncidenceBudget",
    "incidence/CircleIncidence",
    "lines/CollinearRare",
    "rings/SeparatedCircles",
    "rings/TwoRingGeometry",
    "incidence/PinnedIncidences",
    "incidence/PopularCircumcenters",
    "incidence/CircumcenterReconstruction",
    "incidence/CircumcenterField",
    "incidence/CircumcenterTranscendence",
    "incidence/SubfieldCenters",
    "incidence/DistanceFieldGenerators",
    "incidence/DistanceSpectrumDimension",
    "incidence/DistanceAlgebraicDimension",
    "incidence/IndependentCoordinateBound",
    "finite/DiameterArc",
    "finite/HullDiameterIncidence",
    "finite/DiameterChart",
    "diameter/RefinedFiber",
    "diameter/DiameterCountBase",
    "diameter/EndpointChart",
    "diameter/DiameterCount",
    "incidence/DiameterDegree",
    "incidence/CircumcenterConcentration",
    "incidence/OneRareConcentration",
    "incidence/OneRareTranscendence",
    "incidence/UniquePlanarDistances",
    "incidence/HorizontalPerturbation",
    "incidence/HorizontalPerturbationBounds",
    "finite/ScarceColourCover",
    "finite/RareGraphTuran",
    "finite/PaletteGraph",
    "incidence/SingleDistanceCodegrees",
    "finite/IndependentPaletteDeficit",
    "incidence/IndependentDistanceRank",
    "incidence/SingleDistanceCube",
    "incidence/CriticalCoordinateRank",
    "incidence/PopularSpecialization",
    "incidence/FrequentDistanceWitness",
]


def main(mode, packet, results):
    if mode == "cache":
        imports = set()
        for source in PURE:
            text = (packet / (source + ".lean")).read_text(encoding="utf-8")
            imports.update(re.findall(r"^(?:public )?import (Mathlib(?:\.\w+)+)", text, re.MULTILINE))
        subprocess.run(["lake.exe", "exe", "cache", "get", *sorted(imports)], check=True)
        actual = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
        if actual != "0df444a360eaa60ab8c11dca51a86af692955474":
            raise ValueError("wrong Mathlib commit " + actual)
        return 0
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = PURE if mode == "pure" else PHYSICAL
    return checker.main(packet, results)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()))
