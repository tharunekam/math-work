"""Assemble the verified 5–8 theorem for the precise H1 proposed in upstream PR 125812."""
import argparse
import re
from pathlib import Path
from pack_seven import IMPORT, single_file_body, specialize

TARGET = "erdos-132.R1.H1.R1.H4.R1.H1"
PARENT = "R_erdos_132_R1_H1_R1_H4_R1"
SOURCE_DIRS = ("diameter", "eight", "finite", "incidence", "lines", "seven", "six")
WRAPPER = """
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H4_R1.H1 := by
  intro A hlo hhi _
  exact Erdos132.SmallCardinalities.five_through_eight A hlo hhi
"""


def pack(packet, output):
    paths = {}
    for directory in SOURCE_DIRS:
        for path in (packet / directory).glob("*.lean"):
            if path.stem in paths:
                raise ValueError(f"Duplicate research module {path.stem}")
            paths[path.stem] = path
    bodies = []
    mathlib = set()
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = paths[name].read_text()
        # Retain the unrestricted 5–8 proof. Only replace decision-enabled
        # numeric simplification as in the accepted seven-site proof.
        source = specialize("Range" + name, source)
        # Mathlib also declares the token ≤s for a spanning subgraph. Separate
        # it from the following identifier when all 77 modules share imports.
        source = source.replace("≤sqDist", "≤ sqDist")
        if name == "FiveCycle":
            # FiveColors and FiveCycle each define 32 module-private case splits
            # in Erdos132.FiveColors. Give the latter its own names when inlined.
            blocks = set(re.findall(r"\bprivate theorem (block\d+)\b", source))
            if blocks != {f"block{i}" for i in range(32)}:
                raise ValueError("FiveCycle case partition has changed")
            source = re.sub(r"\bblock(\d+)\b", r"fiveCycleBlock\1", source)
        for dep in IMPORT.findall(source):
            if dep in paths:
                visit(dep)
            elif dep == "Mathlib" or dep.startswith("Mathlib."):
                mathlib.add(dep)
            elif dep in {"Init", "Init.Data.List.MinMax", "Init.Data.List.Pairwise", "Std"}:
                # The pinned Mathlib umbrella reexports these Lean core modules.
                mathlib.add("Mathlib")
            elif dep != "OMAStatements.S_erdos_132":
                raise ValueError(f"Unhandled prerequisite {dep} in {name}")
        bodies.append(single_file_body(name, source))

    visit("SmallCardinalities")
    imports = [f"import OMAReductions.{PARENT}", *[f"import {s}" for s in sorted(mathlib)]]
    source = "\n".join(imports) + "\n\n" + "\n".join(bodies) + WRAPPER
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(source)
    print(f"{len(bodies)} modules, {len(source.encode())} bytes, {output}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    pack(args.packet, args.output)

