#!/usr/bin/env python3
"""Strict pinned compilation and independent replay for owned semantic modules."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[4]
workspace = root.parent
name = sys.argv[1]
assert re.fullmatch(r"Semantic[A-Za-z0-9_]+|Rows[A-Za-z0-9_]+", name), name
module = "lemmas.E107SemanticAssembly3823." + name
source = root / (module.replace(".", "/") + ".lean")
sdk = workspace / "runtime/elan/toolchains/leanprover--lean4---v4.33.1"
base = workspace / "runtime/e107-3823/base"
logroot = Path(__file__).resolve().parent / "logs"
logroot.mkdir(exist_ok=True)
index = 1
while (logroot / f"{name}-{index:03d}").exists():
    index += 1
logs = logroot / f"{name}-{index:03d}"
logs.mkdir()
env = os.environ.copy()
assert env.get("OMA_NO_LOCAL_CHECKS", "0") == "0"
assert not env.get("LEAN_SYSROOT"), "unexpected inherited LEAN_SYSROOT"
env["LEAN_PATH"] = ":".join(map(str, (root, base, sdk / "lib/lean")))
env["PATH"] = str(sdk / "bin") + os.pathsep + env.get("PATH", "")
sha = lambda data: hashlib.sha256(data).hexdigest()
record = {"session":"sess-20261211-2010-3823", "module":module,
          "source":str(source), "source_sha256":sha(source.read_bytes()),
          "lean_path":env["LEAN_PATH"], "compiler_bin_first_on_path":str(sdk / "bin"),
          "steps":[], "status":"running"}

def run(label, command):
    stdout, stderr = logs / (label + ".stdout"), logs / (label + ".stderr")
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    start = time.monotonic()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        result = subprocess.run(command, cwd=root, env=env, stdout=out, stderr=err)
    step = {"label":label, "command":command, "cwd":str(root), "started_utc":started,
            "finished_utc":dt.datetime.now(dt.timezone.utc).isoformat(),
            "elapsed_seconds":time.monotonic()-start, "exit_code":result.returncode,
            "stdout_sha256":sha(stdout.read_bytes()), "stderr_sha256":sha(stderr.read_bytes())}
    record["steps"].append(step)
    (logs / "receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(step),flush=True)
    print(stdout.read_text(errors="replace")[-10000:],flush=True)
    print(stderr.read_text(errors="replace")[-3000:],flush=True)
    return result.returncode

rc = run("compile", [str(sdk/"bin/lean"), "-DwarningAsError=true", "-R", str(root),
                      "-o", str(source.with_suffix(".olean")), str(source)])
if rc == 0:
    output = (logs/"compile.stdout").read_text()
    reports = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
    assert reports, "no named axiom reports"
    record["axiom_reports"] = []
    for theorem, phrase, body in reports:
        axioms = [x.strip() for x in body.split(",") if x.strip()]
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (theorem,axioms)
        record["axiom_reports"].append({"declaration":theorem,"axioms":axioms})
    record["object_sha256"] = sha(source.with_suffix(".olean").read_bytes())
    rc = run("kernel", [str(sdk/"bin/leanchecker"), "--verbose", module])
record["status"] = "passed" if rc == 0 else "failed"
(logs/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print("Receipt: " + str(logs/"receipt.json"),flush=True)
raise SystemExit(rc)
