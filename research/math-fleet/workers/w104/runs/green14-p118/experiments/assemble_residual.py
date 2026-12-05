"""Produce a single residual theorem source with one external import.

The input directory is a checked-out W104 packet with the three pinned W04
foundation files placed in its upstream subdirectory.
"""
import argparse
import hashlib
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("packet", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
upstream = {
    "BitWindowSound": "62a51bec663da8430345951121aeb731e7a7e8a9dc090ef21b36e75bbe5da56f",
    "LaneGeometry": "ae62af59ac38ae7424496516cbb14bb325519436ab8121755e07e8046e391bca",
    "PropagationSound": "d540a3aa5a0cf4d4dc945f7e1c582c2c2581d101f4ebfd66a12a6673c7015a18",
}
modules = [*upstream, "LaneIteration", "BranchCover", "PackedCover", "PinnedStart", "StagedSweep", "Residual1146"]
parts = ["import Mathlib.Data.Nat.Bitwise\n"]
for module in modules:
    path = (args.packet / "upstream" if module in upstream else args.packet) / (module + ".lean")
    raw = path.read_bytes()
    if module in upstream and hashlib.sha256(raw).hexdigest() != upstream[module]:
        raise ValueError("unexpected W04 source: " + module)
    lines = raw.decode().splitlines()
    parts.append("\n".join(line for line in lines if not line.startswith("import ")).strip())
source = "\n\n".join(parts) + "\n"
args.output.write_text(source)
print(len(source.encode()), hashlib.sha256(source.encode()).hexdigest())
