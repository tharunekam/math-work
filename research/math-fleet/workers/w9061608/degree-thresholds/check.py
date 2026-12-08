"""Compile the finite degree thresholds against the pinned Mathlib and audit their exports."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
area = Path(__file__).resolve().parent
work = area.parent
formal = root / "formal"
result = root / "result"
result.mkdir(exist_ok=True)
pins = json.loads((work / "checker/inputs.json").read_bytes())
loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


if git(root / "native-loader", "hash-object", str(loader)) != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
    raise ValueError("unexpected Windows loader")
if git(formal, "rev-parse", "HEAD") != pins["formal"]:
    raise ValueError("unexpected formal-conjectures revision")
api = runpy.run_path(str(loader))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
if pins["kernel"] not in version:
    raise ValueError("unexpected Lean revision")
lake = lean.parent / "lake.exe"
with (result / "mathlib-cache.log").open("wb") as out:
    subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=out, stderr=subprocess.STDOUT, check=True)
if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
    raise ValueError("unexpected Mathlib revision")
source = area / "DegreeThresholds.lean"
args = [str(lake), "env", str(lean), "-j1", "-DwarningAsError=true", str(source)]
run = subprocess.run(args, cwd=formal, capture_output=True)
(result / "DegreeThresholds.stdout").write_bytes(run.stdout)
(result / "DegreeThresholds.stderr").write_bytes(run.stderr)
print(run.stdout.decode(errors="replace"), run.stderr.decode(errors="replace"), flush=True)
receipt = {"command": args, "cwd": str(formal), "worker_commit": os.environ["GITHUB_SHA"],
           "version": version, "exit_code": run.returncode, "source_sha256": sha256(source.read_bytes()).hexdigest(),
           "mathlib_revision": pins["mathlib"]}
ok = run.returncode == 0 and not run.stderr
if ok:
    receipt["axioms"] = {decl: api["axioms"](run.stdout.decode(), "W402.DegreeThresholds." + decl)
                         for decl in ("card_bits", "enough_iff_card", "intersects_iff")}
receipt["passed"] = ok
(result / "DegreeThresholds.json").write_text(json.dumps(receipt, indent=2) + "\n")
sys.exit(0 if ok else 1)
