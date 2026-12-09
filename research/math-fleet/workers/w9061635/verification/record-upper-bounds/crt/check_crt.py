from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

workspace = Path.cwd()
formal = workspace / "formal"
results = workspace / "results"
objects = formal / ".lake/build/lib/lean"
objects.mkdir(parents=True, exist_ok=True)
sources = [
    workspace / "gap/research/math-fleet/workers/w47/runs/wilson-crt-spacing/ShortGap.lean",
    *[workspace / "worker/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/" / (name + ".lean")
      for name in ("PrimeCuts", "ShortPrimeProduct", "OddSupport")],
]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
checks = []
for source in sources:
    name = source.stem
    target = formal / source.name
    shutil.copyfile(source, target)
    obj = objects / (name + ".olean")
    command = ["lake", "env", "lean", "-j1", "-DElab.async=false", "-M6500",
               "-DwarningAsError=true", "-o", obj.relative_to(formal).as_posix(), target.name]
    run = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = results / (name + ".log")
    log.write_bytes(run.stdout)
    print(run.stdout.decode("utf-8", errors="replace"), flush=True)
    row = dict(module=name, command=command, source_sha256=digest(source), exit=run.returncode,
               output_sha256=digest(log))
    if obj.is_file():
        row["object_sha256"] = digest(obj)
    checks.append(row)
    (results / "receipts.json").write_text(json.dumps(checks, indent=2)+"\n", encoding="utf-8")
    if run.returncode:
        sys.exit(1)
    if b"sorryAx" in run.stdout or b"Lean.ofReduceBool" in run.stdout:
        raise ValueError("unapproved axiom in audit")
