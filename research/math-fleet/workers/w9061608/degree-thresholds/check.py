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
def audit(source, label, declarations, source_commit):
    command = [str(lake), "env", str(lean), "-j1", "-DwarningAsError=true", str(source)]
    proc = subprocess.run(command, cwd=formal, capture_output=True)
    (result / (label + ".stdout")).write_bytes(proc.stdout)
    (result / (label + ".stderr")).write_bytes(proc.stderr)
    print(proc.stdout.decode(errors="replace"), proc.stderr.decode(errors="replace"), flush=True)
    receipt = {"command": command, "cwd": str(formal), "worker_commit": source_commit,
               "version": version, "exit_code": proc.returncode,
               "source_sha256": sha256(source.read_bytes()).hexdigest(), "mathlib_revision": pins["mathlib"]}
    clean = proc.returncode == 0 and not proc.stderr
    if clean:
        receipt["axioms"] = {decl: api["axioms"](proc.stdout.decode(), decl) for decl in declarations}
        clean = all(set(used) <= {"propext", "Classical.choice", "Quot.sound"}
                    for used in receipt["axioms"].values())
    receipt["passed"] = clean
    (result / (label + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, ensure_ascii=True), flush=True)
    return clean


thresholds = ["W402.DegreeThresholds." + x for x in ["card_bits", "enough_iff_card", "intersects_iff"]]
threshold_ok = audit(area / "DegreeThresholds.lean", "DegreeThresholds", thresholds, os.environ["GITHUB_SHA"])
source = work / "cache-repair/Cached.lean"
candidate = source.read_bytes()
if sha256(candidate).hexdigest() != "476838a61c337914d42dfdbb212cbe1bb46efff2c2041699ea65062b15ecbf6f":
    raise ValueError("unexpected cache-integrated graph proof")
prefix, separator, _ = candidate.partition(b"namespace W402.LongestPath.Fixed.P03\n")
first, rest = prefix.split(b"\n", 1)
if not separator or first != b"import " + pins["target_module"].encode():
    raise ValueError("unexpected canonical or packet boundary")
declarations = ["W402.LongestPath.PackedBoard." + name for name in
                ["rowBits_mem", "embedding_of_positive", "real_included", "fastChildren_eq"]]
declarations += ["W402.EndpointMasks.sweepRowsAll_eq", "W402.LongestPath.Fixed.not_real_of_visit",
                 "W402.LongestPath.Fixed.bounded_two_defects_of_wire"]
module = result / "CachedGraph.lean"
module.write_bytes(rest + b"\n" + b"".join(b"#print axioms " + d.encode() + b"\n" for d in declarations))
graph_ok = audit(module, "CachedGraph", declarations, os.environ["GITHUB_SHA"])
sys.exit(0 if threshold_ok and graph_ok else 1)
