"""Rebuild the 52 proved projection modules, then the sound checker and bound case 10.
Run from this directory: python3 reproduce.py /absolute/path/to/lean-4.33.1-linux
This is a numerical result only, never an official registered H2 verdict.
"""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
PROJECTION = HERE.parent / "canonical-chunks-proposal" / "separate"
prior = json.loads((PROJECTION / "hosted-receipt.json").read_bytes())
assert prior["component_accepted"] and len(prior["checks"]) == 52
runtime = Path(sys.argv[1]).resolve()
expected = {row["module"]: row["source"]["sha256"] for row in prior["checks"]}
names = [*expected, "BoundCore", "BoundCase10"]
result = {"session": "sess-20261210-0027-b95b", "scope": "Init-only projected selected-base refutation for case 10.",
          "registered_H2_accepted": False, "checks": []}
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, PATH=str(runtime / "bin") + ":" + os.environ["PATH"], LEAN_PATH=str(work))
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    result["version"] = version
    for name in names:
        src = (PROJECTION if name in expected else HERE) / (name + ".lean")
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        if name in expected:
            assert digest == expected[name], name
        shutil.copyfile(src, work / src.name)
        obj = work / (name + ".olean")
        row = {"module": name, "source_sha256": digest, "checks": []}
        result["checks"].append(row)
        for command in [
            ["lean", "--root=.", "-j1", "-s65536", "-M1800", "-DElab.async=false", "-DwarningAsError=true",
             "-o", obj.name, src.name], ["leanchecker", "-v", name]
        ]:
            start = time.monotonic()
            p = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=150)
            row["checks"].append({"command": command, "exit_code": p.returncode, "seconds": time.monotonic()-start,
                                  "stdout": p.stdout, "stderr": p.stderr,
                                  "cumulative_child_peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
            (HERE / "new-receipt.json").write_text(json.dumps(result, indent=2)+"\n")
            if p.returncode:
                print(p.stdout, p.stderr, file=sys.stderr)
                raise SystemExit(p.returncode)
            assert obj.is_file() and obj.stat().st_size > 0
            if command[0] == "lean" and name == "BoundCase10":
                for theorem in ["decodedCase10Replay", "units10_eq", "canonicalCase10"]:
                    prefix = "'" + theorem + "' depends on axioms: "
                    reports = [line for line in p.stdout.splitlines() if line.startswith(prefix)]
                    if not reports:
                        assert "'" + theorem + "' does not depend on any axioms" in p.stdout
                    else:
                        assert len(reports) == 1
                        assert set(reports[0][len(prefix):].strip("[]").split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}
        row["object"] = {"bytes": obj.stat().st_size, "sha256": hashlib.sha256(obj.read_bytes()).hexdigest()}
        row["accepted"] = True
        print(name, "accepted", flush=True)
    result["projected_case10_accepted"] = len(result["checks"]) == 54 and all(x["accepted"] for x in result["checks"])
    (HERE / "new-receipt.json").write_text(json.dumps(result, indent=2)+"\n")
