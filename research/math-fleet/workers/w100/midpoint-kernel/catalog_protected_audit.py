"""Independent research audit for the exact catalog type and standard axiom set."""
import hashlib
import json
from pathlib import Path
import re
import secrets
import subprocess
import sys
import time

source, result = map(Path, sys.argv[1:3])
data = source.read_bytes()
expected = "9ee34099ebb106cd0a57dacb98c20aa7f541d0b861a6e510205d587da4aa385e"
assert hashlib.sha256(data).hexdigest() == expected
statement = Path("OMAStatements/S_arxiv_2609_07551.lean").read_bytes()
assert hashlib.sha256(statement).hexdigest() == "6ff69146b8232d6ce33ae69660e924161939da1538c892e91a657b3f6ff2db5a"
audit = Path("CatalogRootedAudit.lean")
nonce = "OMA_AUDIT_" + secrets.token_hex(16)
guard = "example : type_of% @_root_.OMA.S_arxiv_2609_07551.main := _root_.OMA.solution"
appended = f'\n{guard}\n#print "{nonce}"\n#print axioms _root_.OMA.solution\n'.encode()
audit.write_bytes(data + appended)
audit_line = (data + appended).count(b"\n")
start = time.monotonic()
with (result / "combined.jsonl").open("wb") as output, (result / "combined.stderr").open("wb") as errors:
    command = ["timeout", "1800", "lean", "-DmaxErrors=1000", "--json", str(audit)]
    status = subprocess.run(command, stdout=output, stderr=errors).returncode
elapsed = round(time.monotonic() - start, 3)
messages = []
for line in (result / "combined.jsonl").read_bytes().splitlines():
    try:
        m = json.loads(line)
    except (ValueError, UnicodeError):
        continue
    if isinstance(m, dict):
        messages.append(m)

def at(m, number):
    pos = m.get("pos", {})
    return (m.get("fileName") == str(audit) and m.get("severity") == "information"
            and not m.get("caption") and pos.get("column") == 0 and pos.get("line") == number)

marks = [i for i, m in enumerate(messages) if at(m, audit_line - 1) and m.get("data") == nonce]
reports = []
if len(marks) == 1:
    reports = [m for m in messages[marks[0] + 1:] if re.search(r"depends? on (any )?axioms", m.get("data", ""))]
errors = [m for m in messages if m.get("severity") == "error"]
report = reports[0]["data"].rstrip() if len(reports) == 1 and at(reports[0], audit_line) else None
axioms = None
if report == "'OMA.solution' does not depend on any axioms":
    axioms = []
elif report:
    match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", report)
    if match:
        axioms = sorted(a.strip() for a in match.group(1).split(",") if a.strip())
passed = status == 0 and not errors and axioms is not None and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
summary = {"checker": "independent rooted kernel audit, separate from site intake",
           "bytes": len(data), "sha256": expected, "guard": guard, "audit_line": audit_line,
           "diagnostic_limit": 1000, "elapsed_seconds": elapsed, "returncode": status, "compiler_errors": len(errors),
           "report": report, "axioms": axioms, "passed": passed}
(result / "rooted-audit.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
if not passed:
    print(json.dumps(errors[:6], ensure_ascii=False)[:12000])
    sys.exit(1)
