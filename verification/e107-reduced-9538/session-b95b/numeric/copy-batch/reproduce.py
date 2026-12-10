"""Rebuild the 52 projection modules and BoundCore, then the copy decoder, cases and aggregate.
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
BOUND = HERE.parent / "bound-case10"
prior_bound = json.loads((BOUND / "receipt.json").read_bytes())
assert prior_bound["all_requested_passed"] and len(prior_bound["checks"]) == 54
bound_core = next(r for r in prior_bound["checks"] if r["module"] == "BoundCore")
manifest = json.loads((HERE / "receipt.json").read_bytes())
batch = {r["module"]: r["source_sha256"] for r in manifest["checks"]}
assert len(batch) == 35 and "CopyBatch" in batch and "CopyCore" in batch
sample = json.loads((HERE / "packing.json").read_bytes())["sample"]
assert len(sample) == 33
assert all(batch["Copy" + str(r["index"])] == r["source_sha256"] for r in sample)
names = [*expected, "BoundCore", *batch]
all_sha = {**expected, "BoundCore": bound_core["source_sha256"], **batch}
assert len(names) == len(all_sha) == 88
result = {"session": "sess-20261210-0027-b95b", "scope": "Init-only selected-base refutations for 33 reconstruction indices.",
          "registered_H2_accepted": False, "checks": []}
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, PATH=str(runtime / "bin") + ":" + os.environ["PATH"], LEAN_PATH=str(work))
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    result["version"] = version
    for name in names:
        src = (PROJECTION if name in expected else BOUND if name == "BoundCore" else HERE) / (name + ".lean")
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        assert digest == all_sha[name], name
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
            if command[0] == "lean" and name in batch:
                suffix = {"CopyCore": "certified", "CopyBatch": "allChecked"}.get(name, "fallback" + name[4:])
                for theorem in ["E107Copy91." + suffix]:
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
    result["projected_cases_accepted"] = len(result["checks"]) == 88 and all(x["accepted"] for x in result["checks"])
    (HERE / "new-receipt.json").write_text(json.dumps(result, indent=2)+"\n")
