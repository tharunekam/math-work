"""Audit the standalone prefix-rank theorem against the pinned Mathlib environment."""
import hashlib
import json
import os
from datetime import datetime, timezone
from pathlib import Path
import shutil
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
work = root / "work"
formal = root / "formal"
source = work / "research/math-fleet/workers/w844/alternative/middle-slices/PrefixSlices.lean"
copy = formal / "W844PrefixSlicesStandalone.lean"
shutil.copyfile(source, copy)
args = ["lake", "env", "lean", "-j1", "-M", "5200", "--json", copy.name]
result = subprocess.run(args, cwd=formal, capture_output=True, timeout=360)
stdout = result.stdout.decode("utf-8", errors="replace")
stderr = result.stderr.decode("utf-8", errors="replace")
messages = []
for line in stdout.splitlines():
    try:
        messages.append(json.loads(line))
    except ValueError:
        continue
errors = [m for m in messages if m.get("severity") == "error"]
info = [m.get("data", "") for m in messages if m.get("severity") == "information"]
audit = next((s for s in info if "W844.PrefixSlices.weighted_correct" in s), None)
for error in errors:
    print(json.dumps({"pos":error.get("pos"),"data":error.get("data")}, ensure_ascii=True), flush=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if audit and "depends on axioms:" in audit:
    report = audit.split("depends on axioms:",1)[1].strip().strip("[]")
    audit_ok = {x.strip() for x in report.split(",") if x.strip()} <= allowed
else:
    audit_ok = bool(audit and "does not depend on any axioms" in audit)
accepted = result.returncode == 0 and not errors and audit_ok
def git(repo, *parts):
    return subprocess.check_output(["git", "-C", str(repo), *parts], text=True).strip()
run = os.environ["GITHUB_RUN_ID"]
data = {"run":run,"observed_at":datetime.now(timezone.utc).isoformat(),"worker":git(work,"rev-parse","HEAD"),
        "formal":git(formal,"rev-parse","HEAD"),"mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD"),
        "checker":args,"source_blob":git(work,"hash-object",str(source)),"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
        "exit":result.returncode,"errors":errors,"axioms":audit,"accepted":accepted,"stdout":stdout,"stderr":stderr}
path = root / "results" / "standalone-prefix.json"
path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
import base64
online = ("repos/tharunekam/math-work/contents/research/math-fleet/workers/w844/alternative/middle-slices/"
          "verification/prefix-standalone-" + run + "-" + os.environ["GITHUB_RUN_ATTEMPT"] + ".json")
payload = {"branch":"research/math-fleet/w844","message":"A247824 H4: preserve the standalone native prefix-rank verdict [skip ci]",
           "content":base64.b64encode(path.read_bytes()).decode()}
subprocess.run(["gh","api","-X","PUT",online,"--input","-"],input=json.dumps(payload),text=True,
               stdout=subprocess.DEVNULL,check=True)
print(json.dumps({"accepted":accepted,"errors":len(errors),"axiom_report":audit}), flush=True)
sys.exit(0 if accepted else 1)
