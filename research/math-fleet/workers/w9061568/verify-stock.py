"""Verify self-auditing Lean helpers with the pinned stock compiler."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

p = argparse.ArgumentParser()
p.add_argument("lean")
p.add_argument("source")
p.add_argument("source_commit")
args = p.parse_args()
source = Path(args.source).resolve()
if not re.fullmatch("[0-9a-f]{40}", args.source_commit):
    p.error("expected a complete Git commit ID for the source")
version = subprocess.check_output([args.lean, "--version"], text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    p.error("the specified compiler has a different commit")
command = [args.lean, "-j1", "-DwarningAsError=true", source.name]
result = subprocess.run(command, cwd=source.parent, capture_output=True, text=True)
source_bytes = source.read_bytes()
audits = []
for line in result.stdout.splitlines():
    found = re.fullmatch(r"'([^']+)' (depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    if not found:
        continue
    axioms = sorted(a.strip() for a in (found[3] or "").split(",") if a.strip())
    audits.append({"theorem": found[1], "axioms": axioms})
expected = len(re.findall(r'^#print axioms\s', source_bytes.decode(), re.MULTILINE))
ok = result.returncode == 0 and expected > 0 and expected == len(audits) and all(
    set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for audit in audits)
print(json.dumps({"source": source.name, "source_commit": args.source_commit,
    "sha256": hashlib.sha256(source_bytes).hexdigest(), "lean": version,
    "command": command, "stdout": result.stdout, "stderr": result.stderr,
    "exit_status": result.returncode, "axiom_audits": audits, "accepted": ok,
    "scope": "Helper theorems. The registered R22.H2 has no verdict."}, indent=2))
raise SystemExit(0 if ok else 1)
