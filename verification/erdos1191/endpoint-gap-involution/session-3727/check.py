"""Check the fixed-offset involution from a clean directory with the pinned Lean release on PATH."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

module = "EndpointGapInvolution3727"
ns = "EndpointGapInvolution"
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
report = {"source_sha256": sha(module+".lean"), "import": "Init", "commands": [], "passed": False}
def run(command):
    process = subprocess.run(command, capture_output=True, text=True)
    report["commands"].append({"argv": command, "exit": process.returncode,
                               "stdout": process.stdout, "stderr": process.stderr})
    Path("involution-receipt.json").write_text(json.dumps(report, indent=2)+"\n")
    process.check_returncode()
    return process.stdout

version = run(["lean", "--version"])
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
run(["lean", "-j1", "-DwarningAsError=true", "-o", module+".olean", module+".lean"])
run(["leanchecker", "-v", module])
source = Path(module+".lean").read_text()
names = [ns+"."+n for n in re.findall(r"^theorem (\w+)",source,re.M)]
Path("AuditInvolution.lean").write_text("import "+module+"\n\n/-! Check the axioms of every public theorem. -/\n"+"".join("#print axioms "+n+"\n" for n in names))
output=run(["lean","-j1","-DwarningAsError=true","AuditInvolution.lean"])
report["axioms"] = {}
for name in names:
    match = re.search(re.escape("'"+name+"' ")+r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",output)
    assert match, name
    axioms = [a.strip() for a in (match[1] or "").split(",") if a.strip()]
    assert set(axioms) <= {"propext","Classical.choice","Quot.sound"}
    report["axioms"][name] = axioms
report["olean_sha256"] = sha(module+".olean")
report["passed"] = True
Path("involution-receipt.json").write_text(json.dumps(report, indent=2)+"\n")
print("verified", len(names), "public theorems", report["source_sha256"])
