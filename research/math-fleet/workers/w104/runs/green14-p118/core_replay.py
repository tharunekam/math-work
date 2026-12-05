"""Compile the Green14 engine using only the pinned Lean distribution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

MODULES = ["BitWindowSound", "LaneGeometry", "PropagationSound", "LaneIteration", "BranchCover",
           "PackedCover", "PinnedStart", "StagedSweep", "BoardCriterion", "ConstructedPacking", "ResData", "StripeCover", "Fast1146", "Residual1146"]
IMPORTS = "prelude\nimport Init.Data.Nat.Bitwise.Lemmas\nimport Init.Data.Fin.Lemmas\nimport Init.Omega\nimport Init.RCases"

def core_source(name, source):
    if name == "BitWindowSound":
        source = source.replace("import Mathlib.Data.Nat.Bitwise", IMPORTS)
    if name == "LaneGeometry":
        source = source.replace("import Mathlib.Data.Nat.Bitwise", "import BitWindowSound")
        source = source.replace(", Nat.add_left_comm]", "]")
    source = source.replace("Nat.lor_assoc", "Nat.or_assoc")
    for alias in ("one_mul", "lt_of_lt_of_le"):
        source = re.sub(r"(?<![.\w])" + alias + r"\b", "Nat." + alias, source)
    return re.sub(r"(?m)^( *)by_contra (\w+)$", r"\1apply Classical.byContradiction\n\1intro \2", source)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--w04", required=True, type=Path, help="Directory containing W04's three propagation sources")
    parser.add_argument("modules", nargs="*", choices=MODULES)
    args = parser.parse_args()
    lean, build = args.lean.resolve(), args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    base = Path(__file__).resolve().parent
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "4.33.1" not in version or "819816b2" not in version:
        raise SystemExit("unexpected Lean version: " + version)
    for name in args.modules or MODULES:
        source = next(p for folder in (base, base/"experiments", args.w04) if (p := folder/(name+".lean")).exists())
        original = source.read_bytes()
        generated = core_source(name, original.decode()).encode()
        (build/(name+".lean")).write_bytes(generated)
        command = [str(lean), "-M", "850", "-j1", "-o", name+".olean", name+".lean"]
        start = time.monotonic()
        with (build/(name+".log")).open("w") as log:
            result = subprocess.run(command, cwd=build, stdout=log, stderr=subprocess.STDOUT,
                                    env={**os.environ, "LEAN_PATH":str(build)})
        stdout = (build/(name+".log")).read_text()
        record = {"module":name, "version":version, "command":command[1:], "source_sha256":digest(original),
                  "core_sha256":digest(generated), "exit":result.returncode, "seconds":round(time.monotonic()-start, 3), "output":stdout}
        (build/(name+".json")).write_text(json.dumps(record, indent=2)+"\n")
        print(json.dumps(record), flush=True)
        if result.returncode or "sorryAx" in stdout:
            raise SystemExit(1)

if __name__ == "__main__":
    main()
