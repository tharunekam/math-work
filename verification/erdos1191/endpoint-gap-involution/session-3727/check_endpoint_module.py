"""Run from a Lean search path containing the pinned Mathlib and the module's imports."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone

parser = argparse.ArgumentParser()
parser.add_argument("module")
parser.add_argument("namespace")
parser.add_argument("receipt")
parser.add_argument("--source-commit", required=True)
args = parser.parse_args()
source = Path(args.module + ".lean")
output = Path(args.receipt)
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
record = {"source_commit": args.source_commit, "source_sha256": digest(source),
          "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "passed": False, "commands": []}

def save():
    output.write_text(json.dumps(record, indent=2) + "\n")

def check(command):
    start = datetime.now(timezone.utc)
    proc = subprocess.run(command, capture_output=True, text=True)
    record["commands"].append({"argv": command, "start_utc": start.isoformat(), "exit": proc.returncode,
                               "seconds": round((datetime.now(timezone.utc)-start).total_seconds(),2),
                               "stdout": proc.stdout, "stderr": proc.stderr})
    save()
    proc.check_returncode()
    return proc.stdout

version = check(["lean", "--version"])
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
check(["lean", "-j1", "-DwarningAsError=true", "--json", "-o", args.module+".olean", str(source)])
check(["leanchecker", "-v", args.module])
public_names = [args.namespace+"."+s for s in re.findall(r"^theorem (\w+)", source.read_text(), re.M)]
assert public_names
audit = Path("Audit"+args.module+".lean")
audit.write_text("module\npublic import " + args.module + "\n/-! Verify every public theorem's axiom dependencies. -/\n"
                 + "".join("#print axioms "+s+"\n" for s in public_names))
out = check(["lean", "-j1", "-DwarningAsError=true", str(audit)])
record["axioms"] = {}
for name in public_names:
    result = re.search(re.escape("'"+name+"' ")+r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out)
    assert result, name
    axioms = [a.strip() for a in (result[1] or "").split(",") if a.strip()]
    assert set(axioms) <= {"propext","Classical.choice","Quot.sound"}, (name, axioms)
    record["axioms"][name] = axioms
record["artifact_hashes"] = {p.name: digest(p) for p in (Path(args.module+".olean"),Path(args.module+".olean.private")) if p.exists()}
record["passed"] = True
save()
print("Verified", len(public_names), "theorems from", source)
