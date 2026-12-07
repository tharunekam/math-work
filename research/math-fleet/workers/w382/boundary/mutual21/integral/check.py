"""Replay the physical certificates and collect the original kernel output for each import."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
mutual = here.parent
build = Path(sys.argv[1]).resolve()
build.mkdir(parents=True, exist_ok=True)
compiler = shutil.which("lean")
version = subprocess.check_output([compiler, "--version"], text=True).strip()
assert version == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
records = []
gaps = re.compile(rb"\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*(axiom|unsafe)\s", re.M)

def verify(source):
    module = source.stem
    raw = source.read_bytes()
    assert not gaps.search(raw), module
    target = build / source.name
    target.write_bytes(raw)
    command = [compiler, "-DwarningAsError=true", "-s", "262144", "-j1", "-M4096",
               "-o", module + ".olean", source.name]
    (build / (module + ".command.json")).write_text(json.dumps(command) + "\n")
    logfile = build / (module + ".log")
    with logfile.open("wb") as log:
        result = subprocess.run(command, cwd=build, env=os.environ | {"LEAN_PATH": str(build)},
                                stdout=log, stderr=subprocess.STDOUT, timeout=5400)
    output = logfile.read_text()
    print(output, flush=True)
    assert result.returncode == 0 and not re.search(r"(?m)\b(error|warning):", output)
    expected = re.findall(rb"^#print axioms (\w+)$", raw, re.M)
    reports = {}
    for desc in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output):
        name = desc[1].split(".")[-1]
        ds = sorted(x.strip() for x in (desc[2] or "").split(",") if x.strip())
        assert set(ds) <= {"Classical.choice", "Quot.sound", "propext"} and name not in reports
        reports[name] = ds
    assert set(reports) == {name.decode() for name in expected}, module
    records.append({"module": module, "source_sha256": sha256(raw).hexdigest(), "command": command,
                    "stdout": output, "exit_status": result.returncode, "axioms": reports,
                    "object_sha256": sha256((build / (module + ".olean")).read_bytes()).hexdigest()})
    (build / (module + ".receipt.json")).write_text(json.dumps(records[-1], indent=2) + "\n")

opposed = mutual.parent / "opposed-difference-packing"
for args in ([opposed / "verify.mjs"], [here / "verify.mjs", mutual.parent / "crossing-residuals21.tsv", here / "lower29.json"],
             [here / "reproduce.mjs"], [mutual / "step-covers/bind-lean.mjs"]):
    run = subprocess.run(["node", *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    assert not run.stderr
    (build / (args[0].parent.name + "-" + args[0].stem + ".json")).write_bytes(run.stdout)
verify(opposed / "OpposedDifferencePacking.lean")
verify(mutual / "fractional/lean/FiniteWeakDuality.lean")
verify(mutual / "step-covers/StepCoverKernel.lean")
verify(here / "IntegralCover.lean")
for part in sorted(here.glob("Lower29Leaves*.lean")):
    verify(part)
verify(here / "Lower29.lean")
report = {"compiler": version, "source_commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "commands": records, "exit_status": 0}
(build / "original.json").write_text(json.dumps(report, indent=2) + "\n")
