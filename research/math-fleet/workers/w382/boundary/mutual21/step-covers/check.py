"""Compile the standalone finite residual theorem and save the original checker output."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
dest = Path(sys.argv[1]).resolve()
dest.mkdir(exist_ok=True, parents=True)
source = root / "StepCoverKernel.lean"
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
for script in ("replay.mjs", "bind-lean.mjs"):
    result = subprocess.run(["node", str(root/script)], check=True, capture_output=True)
    (dest/(script+".stdout")).write_bytes(result.stdout)
text = source.read_text(encoding="utf8")
assert not re.search(r"\b(?:sorry|admit|native_decide|implemented_by|sorryAx)\b|^\s*(?:axiom|unsafe)\s", text, re.M)
obj = dest / "StepCoverKernel.olean"
obj.unlink(missing_ok=True)
argv = ["lean", "-j1", "-M4096", "-s", "262144", "-DwarningAsError=true",
        "-o", str(obj), source.name]
with (dest/"kernel.stdout").open("wb") as log:
    outcome = subprocess.run(argv, cwd=root, stdout=log, stderr=subprocess.STDOUT, timeout=3600)
output = (dest/"kernel.stdout").read_bytes()
decls = re.findall(r"^#print axioms (\w+)$", text, re.M)
reports = {}
for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output.decode()):
    name = match[1].split(".")[-1]
    reports[name] = sorted(x.strip() for x in (match[2] or "").split(",") if x.strip())
receipt = {"version":version,"source_commit":os.environ.get("GITHUB_SHA"),"command":argv,
           "exit_status":outcome.returncode,"source_sha256":sha256(source.read_bytes()).hexdigest(),
           "stdout_sha256":sha256(output).hexdigest(),"axioms":reports}
if obj.is_file():
    receipt["olean_sha256"] = sha256(obj.read_bytes()).hexdigest()
(dest/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
assert outcome.returncode == 0 and obj.is_file() and set(reports) == set(decls)
assert not re.search(rb"(?m)\b(?:error|warning):|sorryAx", output)
assert all(set(value) <= {"propext","Classical.choice","Quot.sound"} for value in reports.values())
print(json.dumps(receipt), flush=True)
