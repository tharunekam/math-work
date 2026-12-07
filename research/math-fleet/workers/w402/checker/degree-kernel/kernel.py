"""Compile the independent graph-degree lemmas and measure their four closed equalities."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

root = Path.cwd()
area = Path(__file__).resolve().parent
contract = json.loads((area / "contract.json").read_bytes())
work = root / "result" / "degrees"
work.mkdir(parents=True, exist_ok=True)
lean = Path(os.environ["W402_LEAN"]).resolve()
env = dict(os.environ, LEAN_PATH=str(work))
sha = lambda b: hashlib.sha256(b).hexdigest()
ver = subprocess.check_output([lean, "--version"], text=True).strip()
if contract["lean"] not in ver or "4.33.1" not in ver:
    raise ValueError("unexpected stock Lean version")
records = {}
allow = {"propext", "Quot.sound", "Classical.choice"}
for row in contract["rows"]:
    name = row["module"]
    source = root / row["from"] / "research/math-fleet/workers/w402/" / row["path"]
    raw = source.read_bytes()
    if sha(raw) != row["sha256"]:
        raise ValueError("immutable source differs: " + name)
    local = work / (name + ".lean")
    local.write_bytes(raw)
    if any(not records[d]["passed"] for d in row["deps"]):
        records[name] = {"passed":False, "blocked_by":[d for d in row["deps"] if not records[d]["passed"]]}
        continue
    obj = work / (name + ".olean")
    command = [str(lean), "-j1", "-DwarningAsError=true", "--root="+str(work), "-o", str(obj), str(local)]
    start = time.monotonic()
    try:
        run = subprocess.run(command, cwd=work, env=env, capture_output=True, timeout=100)
        out, err, code = run.stdout, run.stderr, run.returncode
    except subprocess.TimeoutExpired as exc:
        out, err, code = exc.stdout or b"", exc.stderr or b"", 124
    elapsed = time.monotonic()-start
    (work / (name+".stdout")).write_bytes(out)
    (work / (name+".stderr")).write_bytes(err)
    output = out.decode("utf-8", "replace")
    reports = {}
    for export in row["exports"]:
        m = re.search(r"'"+re.escape(export)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
        reports[export] = None if not m else sorted(x.strip() for x in (m.group(1) or "").split(",") if x.strip())
    passed = code == 0 and not err and obj.is_file() and obj.stat().st_size>256 and all(v is not None and set(v)<=allow for v in reports.values())
    records[name] = dict(command=command, source_sha256=sha(raw), exit=code, elapsed=elapsed, passed=passed, axioms=reports, stdout=sha(out), stderr=sha(err), olean_sha256=sha(obj.read_bytes()) if obj.is_file() else None)
    print(name, code, round(elapsed,3), "accepted" if passed else "failed", flush=True)
    print(output,err.decode("utf-8","replace"),sep="",flush=True)
    (work / "receipt.json").write_text(json.dumps({"lean":ver,"evidence":contract["source"],"modules":records},indent=2)+"\n")
if not all(r["passed"] for r in records.values()):
    raise SystemExit(1)
