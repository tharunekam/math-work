"""Build a geometric case above its previously kernel-checked packed board refutation."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ("tree", "lean", "board_dir", "semantics_dir", "build"):
    parser.add_argument(key, type=Path)
parser.add_argument("--node", required=True)
parser.add_argument("--module", default="Pilot")
parser.add_argument("--case-ns", default="W40StagedBoardCase")
args = parser.parse_args()
build = args.build.resolve()
build.mkdir(parents=True, exist_ok=True)
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(args.board_dir.resolve()), str(args.semantics_dir.resolve()), env.get("LEAN_PATH", "")])
module = "Color" + str(int(args.node[1:]))
source = build / (module + ".lean")
generator = here / "geometric_core.py"
subprocess.run([sys.executable, str(generator), str(args.tree), str(source), "--node", args.node, "--module", args.module, "--case-ns", args.case_ns], check=True)
command = [str(args.lean.resolve()), "-j1", "-DElab.async=false", "-s", "131072", "-o", module + ".olean", source.name]
start = time.monotonic()
run = subprocess.run(command, cwd=build, env=env, capture_output=True, text=True)
expect = f"'W40Certificate_{args.node}.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]"
if run.returncode or run.stdout.strip() != expect or run.stderr:
    sys.exit(f"Lean exit {run.returncode}\n{run.stdout}\n{run.stderr}")
summary = {
    "case": args.node, "conclusion": "Under the packet axiom and the original fixed and branch signs, the coloring has one of the four canonical outcomes.",
    "command": command, "lean_version": subprocess.check_output([args.lean, "--version"], text=True).strip(),
    "elapsed_seconds": round(time.monotonic()-start, 3), "exit_code": run.returncode,
    "stdout": run.stdout, "stderr": run.stderr,
    "source_sha256": digest(source), "olean_sha256": digest(build / (module + ".olean")),
    "board_source_sha256": digest(args.board_dir / (args.module + ".lean")),
    "board_olean_sha256": digest(args.board_dir / (args.module + ".olean")),
    "semantics_olean_sha256": digest(args.semantics_dir / "PackedDirect.olean"),
    "original_core_mapping_sha256": digest(args.tree / (args.node + "-core-mapping.json")),
    "generator_sha256": digest(generator)
}
(here / (args.node + "-geometric.json")).write_text(json.dumps(summary, indent=2) + "\n")
(here / (module + ".lean")).write_bytes(source.read_bytes())
print(json.dumps(summary, indent=2))
