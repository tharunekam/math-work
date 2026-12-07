#!/usr/bin/env python3
"""Prepare theorem and axiom checks for the Mathlib 4.36.0 comparison."""
import argparse
import re
from pathlib import Path

GEOMETRY = ["ProjectiveFaceCount","ProjectiveVertexFaces","ProjectiveSeam","ProjectiveLineEdges","ProjectiveEuler","ProjectiveFaceDegrees","ProjectiveEdgeEnds","ProjectiveFaceLowerBound","ProjectiveFaceDeficit","OriginalFaceData","ProjectiveCornerFlags","ProjectiveCornerCounts","ProjectiveCornerDegree"]
STRIPS = ["StripCuts","RealStripCuts","FourSupportStrips","FourLineStrips"]
NAMESPACE = "OMA.P_Erdos101_erdos_101_R22_H1"


def read(path):
    return path.read_text(encoding="utf-8")


def excerpt(source, ranges):
    lines = source.splitlines()
    return "\n".join("\n".join(lines[first - 1:last]) for first, last in ranges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("geometry", "strips", "equivalence"))
    parser.add_argument("--upstream", type=Path, help="open-math-agents checkout at def3976f")
    parser.add_argument("--formal-conjectures", type=Path, help="formal-conjectures checkout at 9097e2f9")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source_dir = Path(__file__).resolve().parent / "deletion"
    output = ["import Mathlib"]
    commands = []
    if args.formal_conjectures is None:
        parser.error("all suites require --formal-conjectures")
    fc = read(args.formal_conjectures / "FormalConjecturesForMathlib/Geometry/2d.lean")
    if args.suite == "geometry":
        if args.upstream is None:
            parser.error("geometry requires --upstream")
        h1 = read(args.upstream / "proofs/Erdos101.erdos_101.R22.H1.lean")
        output.extend([excerpt(fc, [[31,31],[33,33],[50,50],[52,52],[54,54],[56,56],[65,66],[256,258],[260,260]]),
                       "open scoped EuclideanGeometry", "namespace " + NAMESPACE,
                       "noncomputable section", "open EuclideanGeometry", "open scoped Classical Finset BigOperators",
                       excerpt(h1, [[16,1398],[1527,1566]]), "end", "end " + NAMESPACE])
        names = GEOMETRY
    else:
        ranges = [[31,31],[33,33],[50,50],[256,258],[260,260]]
        if args.suite == "equivalence":
            if args.upstream is None:
                parser.error("equivalence requires --upstream")
            ranges = [[31,31],[33,33],[50,50],[52,52],[54,54],[56,56],[65,66],[256,258],[260,260]]
        output.append(excerpt(fc, ranges))
        names = STRIPS
    for name in names:
        if name == "ProjectiveVertexFaces":
            output.extend([excerpt(read(source_dir / "WallCuts.lean"), [[2,486],[633,702]]),
                           "end", "end " + NAMESPACE + ".WallCuts"])
        body = read(source_dir / (name + ".lean"))
        output.append(re.sub(r"^import [^\n]*\n", "", body, flags=re.MULTILINE))
        prefix = NAMESPACE + "." + name if args.suite == "geometry" else "FourPointLines.StripCuts"
        for theorem in re.findall(r"^(?:theorem|lemma) (\w+)", body, flags=re.MULTILINE):
            commands.append("#print axioms " + prefix + "." + theorem)
    if args.suite == "equivalence":
        r22 = read(args.upstream / "reductions/Erdos101.erdos_101.R22.lean")
        target = "OMA.R_Erdos101_erdos_101_R22"
        body = read(source_dir / "StripSparsity.lean")
        output.extend(["", "namespace " + target, "open EuclideanGeometry", excerpt(r22, [[44,51]]),
                       "end " + target, re.sub(r"^import [^\n]*\n", "", body, flags=re.MULTILINE)])
        commands = ["#print axioms FourPointLines.StripCuts.separated_iff_registered"]
    args.output.write_text("\n".join(output + commands) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
