"""Build the canonical second-distance proof from the checked research modules."""
import re
from pathlib import Path
import sys

MODULES = [
    "incidence/SecondDistanceCore",
    "incidence/SecondDistanceReduction",
    "finite/DegreeFourCharge",
    "vesztergombi/RankOneInner",
    "vesztergombi/RankOneMiddle",
    "vesztergombi/InnerArcAlgebra",
    "vesztergombi/InnerThreeOuter",
    "vesztergombi/InnerRedCap",
    "vesztergombi/InnerTwoRed",
    "vesztergombi/InnerEquilateral",
    "vesztergombi/InnerBoundaryLeaf",
    "vesztergombi/RankOneLens",
    "vesztergombi/DiametralFlanks",
    "vesztergombi/OrientedChord",
    "vesztergombi/FanOrder",
    "vesztergombi/OuterFanCharge",
    "vesztergombi/OuterDegrees",
    "vesztergombi/SecondDistanceAssembly"
]
WRAPPER = """/-- The rank-one distance bound of Vesztergombi (1987). -/
theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1.H1 :=
  Erdos132.SecondDistanceAssembly.of_inner_and_chords
    Erdos132.InnerBoundaryLeaf.inner_blue_degree Erdos132.OrientedChord.chords
"""

def pack(packet, output):
    bodies = []
    imports = set()
    for rel in MODULES:
        src = (packet / (rel + ".lean")).read_text()
        imports.update(re.findall(r"^import (Mathlib[.\w]*)$", src, re.M))
        if rel.endswith("/RankOneInner"):
            # Only the definitions, the unique larger distance, and the inner radius bound
            # are used by this proof. Other research lemmas remain in the source module.
            start = src.index("/-- Every rank-zero")
            neighbors = src.index("noncomputable def neighbors (")
            stop = src.index("noncomputable def innerNeighbors (")
            assert 0 < start < neighbors < stop
            src = src[:start] + src[neighbors:stop] + "\nend Erdos132.RankOneInner\n"
        if rel.endswith("/InnerBoundaryLeaf"):
            # The full inner-degree theorem only needs the existence of a leaf.
            start = src.index("/-- At most two neighbors")
            stop = src.index("/-- In a minimum-blue-degree-two")
            assert 0 < start < stop
            src = src[:start] + src[stop:]
        if rel.endswith("/RankOneMiddle"):
            src = src.split("/-- The two other outer neighbors", 1)[0] + "end Erdos132.RankOneMiddle\n"
        lines = [line for line in src.splitlines() if not line.startswith(("import ", "#print axioms "))]
        text = "\n".join(lines).replace("push_neg at", "push Not at").replace("≤s", "≤ s").replace("/--", "/-")
        bodies.append("-- " + rel.rsplit("/", 1)[1] + "\nsection\n" + text.strip() + "\nend\n")
    header = ["import OMAReductions.R_erdos_132_R2_H1_R1", *("import " + m for m in sorted(imports))]
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text("\n".join(header) + "\n\n" + "\n".join(bodies) + "\n" + WRAPPER)

if __name__ == "__main__":
    pack(Path(sys.argv[1]), Path(sys.argv[2]))
