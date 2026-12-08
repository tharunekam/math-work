"""Record the new two-hop identity, then diagnose the existing 19 decision proofs."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

mode = sys.argv[1]
if mode not in {"identity", "helpers", "packets"}:
    raise ValueError("choose identity, helpers, or packets")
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
if mode != "identity" and git(formal, "rev-parse", "HEAD") != pins["formal"]:
    raise ValueError("unexpected formal-conjectures revision")
api = runpy.run_path(str(loader))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
if pins["kernel"] not in version:
    raise ValueError("unexpected Lean revision")
if mode == "identity":
    source = work / "two-hop/CheckCore.lean"
    args = [str(lean), "-DwarningAsError=true", str(source)]
    core = subprocess.run(args, cwd=result, capture_output=True)
    (result / "two-hop.stdout").write_bytes(core.stdout)
    (result / "two-hop.stderr").write_bytes(core.stderr)
    print(core.stdout.decode(errors="replace"), core.stderr.decode(errors="replace"), flush=True)
    exports = [line for line in core.stdout.decode(errors="replace").splitlines()
               if "'W402.EndpointMasks.sweepPairs_eq'" in line]
    core_passed = core.returncode == 0 and len(exports) == 1
    if core_passed and "depends on axioms: [" in exports[0]:
        used = exports[0].split("depends on axioms: [", 1)[1].removesuffix("]").split(", ")
        core_passed = set(used) <= {"propext", "Classical.choice", "Quot.sound"}
    elif core_passed:
        core_passed = exports[0].endswith("does not depend on any axioms")
    (result / "two-hop-receipt.json").write_text(json.dumps({
        "version": version, "command": args, "source": sha256(source.read_bytes()).hexdigest(),
        "worker_commit": os.environ["GITHUB_SHA"], "exit_code": core.returncode,
        "axiom_report": exports, "passed": core_passed}, indent=2) + "\n")
    sys.exit(0 if core_passed else 1)

lake = lean.parent / "lake.exe"
with (result / "mathlib-cache.log").open("wb") as out:
    subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=out, stderr=subprocess.STDOUT, check=True)
if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
    raise ValueError("unexpected Mathlib revision")
stage = root / "packet-modules"
subprocess.run([sys.executable, "-I", str(area / "stage_accelerated.py"), str(work / "domain-width/Repaired.lean"),
                str(area / "verify-original.py"), str(stage), "--timeout", "480"], check=True)
if mode == "helpers":
    manifest = stage / "local-balls/kernel-inputs.json"
    specs = json.loads(manifest.read_bytes())
    manifest.write_text(json.dumps({"PackedHelpers": specs["PackedHelpers"]}, indent=2) + "\n")
verdicts = subprocess.run([lake, "env", sys.executable, str(stage / "local-balls/verify_modules.py"),
                           str(lean), str(result / mode)], cwd=formal)
if verdicts.returncode:
    for file in sorted((result / mode).glob("*.json")):
        record = json.loads(file.read_bytes())
        if isinstance(record, dict) and record.get("passed") is False:
            for log in [file.with_suffix(".stdout"), file.with_suffix(".stderr")]:
                if log.exists():
                    print(log.read_text(encoding="utf-8", errors="replace"), flush=True)
sys.exit(verdicts.returncode)
