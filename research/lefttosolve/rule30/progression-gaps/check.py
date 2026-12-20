from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
RESEARCH = ROOT.parents[0]
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALL = {}
for file in RESEARCH.rglob("*.lean"):
    ALL.setdefault(file.stem, []).append(file)
ACTIONS = ROOT / "native-receipt.json"
LEAN = os.environ.get("LEAN", "lean")
version = subprocess.check_output([LEAN, "--version"], text=True).strip()
if PIN not in version:
    raise RuntimeError("Unexpected compiler version " + version)

files = []
seen = set()
def order(source):
    if source in seen:
        return
    seen.add(source)
    text = source.read_text()
    for line in text.splitlines():
        match = re.fullmatch(r"(?:public )?import (\w[\w.]*)", line.strip())
        if not match:
            continue
        module = match.group(1)
        if module == "Init" or module.startswith("Init.") or module.startswith("Lean."):
            continue
        local = source.with_name(module + ".lean")
        if not local.is_file():
            options = ALL.get(module, [])
            if not options or len({hashlib.sha256(f.read_bytes()).hexdigest() for f in options}) != 1:
                raise RuntimeError(f"Ambiguous import {module} {options}")
            local = options[0]
        order(local)
    files.append(source)

order(ROOT / "ProgressionGaps.lean")
rows = []
exit_code = 0
with tempfile.TemporaryDirectory() as scratch:
    work = Path(scratch)
    env = dict(os.environ, LEAN_PATH=str(work))
    for source in files:
        staged = work / source.name
        staged.write_bytes(source.read_bytes())
        command = [LEAN, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                   "--root=" + str(work), "-o", str(work/(source.stem+".olean")), str(staged)]
        start = time.monotonic()
        result = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
        output = result.stdout
        print(source.stem, result.returncode, output, flush=True)
        rows.append({"module": source.stem, "sourceSha256": hashlib.sha256(staged.read_bytes()).hexdigest(),
                     "seconds": round(time.monotonic()-start, 3), "returncode": result.returncode, "output": output})
        if result.returncode != 0:
            exit_code = result.returncode
            break
if exit_code == 0:
    for declaration in ("odd_lift", "reject_residue", "every_odd_multiple", "simultaneous"):
        if ("'Rule30ProgressionGaps." + declaration + "'") not in rows[-1]["output"]:
            raise RuntimeError("Missing final axiom audit for " + declaration)
    for row in rows:
        for deps in re.findall(r"depends on axioms: \[([^\]]*)\]", row["output"]):
            if set(x.strip() for x in deps.split(",")) - {"propext","Classical.choice","Quot.sound"}:
                raise RuntimeError("Unexpected axiom in " + row["module"])
ACTIONS.write_text(json.dumps({"compiler": version, "exit": exit_code, "modules": rows}, indent=2)+"\n")
raise SystemExit(exit_code)
