from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys

root = Path.cwd()
out = root / "result"
stage = root / "stage"
formal = root / "formal"
lean = (out / "lean-exe.txt").read_text().strip()
paths = (out / "lean-path.txt").read_text().strip().split(os.pathsep)
env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(stage), *(str((formal / x).resolve()) for x in paths)])}
allowed = {"propext", "Classical.choice", "Quot.sound"}
packet = json.loads((stage / "receipts.json").read_bytes())
assert packet["formal_conjectures"] == os.environ["FORMAL"]
assert packet["mathlib"] == os.environ["MATHLIB"]
assert packet["canonical"] == os.environ["CANONICAL"]
modules = {row["module"]: row for row in packet["modules"]}
if sys.argv[1:]:
    additional = json.loads((stage / sys.argv[1]).read_bytes())
    for field in ("canonical", "formal_conjectures", "mathlib", "lean"):
        assert additional[field] == packet[field]
    assert additional["requires"] == "6a1d2363885f3f91cbb4d56b6742953ad3222050"
    for row in additional["modules"]:
        assert row["module"] not in modules
        modules[row["module"]] = row
expected_modules, expected_declarations = (20, 49) if sys.argv[1:] else (18, 43)
assert len(modules) == expected_modules
assert {f.stem for f in stage.glob("*.lean")} == set(modules)
assert sum(len(row["checked_declarations"]) for row in modules.values()) == expected_declarations
passed = True
for mod, original in modules.items():
    file = stage / (mod + ".lean")
    audits = re.findall(r"^#print axioms ([\w.]+)$", file.read_text(), re.M)
    assert sha256(file.read_bytes()).hexdigest() == original["source_sha256"]
    assert set(audits) == set(original["checked_declarations"])
    command = [lean, "-DwarningAsError=true", "-o", mod + ".olean", file.name]
    proc = subprocess.run(command, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stdout = proc.stdout.decode("utf-8", errors="replace")
    print(stdout, flush=True)
    (out / (mod + ".log")).write_bytes(proc.stdout)
    verified = {}
    for decl in audits:
        m = re.search(r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", stdout)
        none = re.search(r"'" + re.escape(decl) + r"' does not depend on any axioms", stdout)
        if m or none:
            verified[decl] = [a.strip() for a in m.group(1).split(",") if a.strip()] if m else []
    diagnostic = bool(re.search(r"(?m)^.*?:\d+:\d+: (error|warning):", stdout))
    accepted = bool(audits) and proc.returncode == 0 and len(verified) == len(audits) and not diagnostic and all(set(v) <= allowed for v in verified.values())
    accepted = accepted and verified == original["checked_declarations"]
    record = {"source_commit": os.environ["SOURCE"], "canonical_base": os.environ["CANONICAL"],
              "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
              "lean": (out / "lean-version.txt").read_text().strip(), "command": command,
              "module": mod, "source_sha256": sha256(file.read_bytes()).hexdigest(),
              "stdout_sha256": sha256(proc.stdout).hexdigest(), "exit": proc.returncode,
              "audits": verified, "expected": audits, "accepted": accepted}
    print(json.dumps(record), flush=True)
    (out / (mod + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    passed = passed and accepted
sys.exit(0 if passed else 1)
