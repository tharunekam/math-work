"""Compile the physical bound and its conditional converse on the original objects."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1]).resolve()
EXPECTED = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULES = (
    ["Catalogue53791Exclusion", "Catalogue53791Physical", "Catalogue53791SuccessorRow"]
    + [f"Catalogue53791SuccessorRows{i:02d}" for i in range(19)]
    + ["Catalogue53791SuccessorData", "Catalogue53791Witness", "Catalogue53791Sizes", "Catalogue53791ExactFromPrime"]
)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.33.1," not in version or EXPECTED not in version:
    raise SystemExit(version)
original = json.loads((OUT / "receipt.json").read_text())
if original["modules"]["Support53791Catalogue"]["kernel"]["exit"] != 0:
    raise SystemExit("Original coverage object has no passing kernel check")
env = {**os.environ, "LEAN_PATH": str(OUT), "LEAN_NUM_THREADS": "1"}
report = {"lean": version, "original_receipt_sha256": digest(OUT/"receipt.json"), "modules": {}}
failed = False

for name in MODULES:
    src = OUT / (name+".lean")
    shutil.copyfile(HERE / src.name, src)
    row = report["modules"][name] = {"source_sha256": digest(src)}
    for tag, command in [
        ("compiler", ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                      "--root=.", "-o", name+".olean", src.name]),
        ("kernel", ["leanchecker", name]),
    ]:
        log = OUT / (name+"."+tag+".log")
        start = time.monotonic()
        with log.open("w") as output:
            proc = subprocess.run(command, cwd=OUT, env=env, stdout=output, stderr=subprocess.STDOUT)
        row[tag] = {"command": command, "exit": proc.returncode, "seconds": round(time.monotonic()-start,3),
                    "log_sha256": digest(log)}
        if tag == "compiler" and proc.returncode == 0:
            row["object_sha256"] = digest(OUT / (name+".olean"))
        (OUT / "local-law-receipt.json").write_text(json.dumps(report, indent=2)+"\n")
        print(name, tag, proc.returncode, flush=True)
        if proc.returncode:
            failed = True
            break
raise SystemExit(int(failed))
