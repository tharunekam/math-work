from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
target = Path(sys.argv[1]).resolve()
target.mkdir(parents=True, exist_ok=True)
environment = dict(os.environ)
environment["LEAN_PATH"] = str(target) + os.pathsep + environment.get("LEAN_PATH", "")
version = subprocess.check_output(["lean", "--version"], text=True, env=environment).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise ValueError("unexpected stock Lean: " + version)
receipt = {"version": version, "revision": os.environ["GITHUB_SHA"], "modules": []}
def record():
    (target / "receipt.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf8")
for module in ["OddDiameterChords","NineCycleGeometry","NineCyclePalette","NineCycleFibers","FiveSeedObstructions"]:
    src = (root / (module + ".lean")).read_bytes()
    (target / (module + ".lean")).write_bytes(src)
    cmd = ["lean","-j1","-o",module+".olean",module+".lean"]
    check = subprocess.run(cmd, cwd=target, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = check.stdout.decode("utf8", errors="strict")
    print(module, log, flush=True)
    receipt["modules"].append({"name":module, "sha256":hashlib.sha256(src).hexdigest(),
       "command":cmd,"exit_code":check.returncode,"log":log})
    record()
    if check.returncode:
        raise SystemExit(check.returncode)
    if "warning:" in log or "error:" in log:
        raise ValueError("Lean diagnostics for " + module)
    expected = src.decode().count("#print axioms ")
    audit = [line for line in log.splitlines() if "depends on axioms:" in line or "does not depend on any axioms" in line]
    if len(audit) != expected:
        raise ValueError("missing kernel audit for "+module)
    for line in audit:
        if "depends on axioms:" not in line:
            continue
        match = re.search(r"\[([^\]]*)\]", line)
        if not match or not set(s.strip() for s in match[1].split(",")).issubset({"propext","Classical.choice","Quot.sound"}):
            raise ValueError("unapproved axiom: " + line)
receipt["complete"] = True
record()
