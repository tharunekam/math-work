from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

root = Path.cwd()
worker = root / "evidence/research/math-fleet/workers/w402/"
here = Path(__file__).resolve().parent
stage = root / "slot-calibration"
(stage / "local-balls").mkdir(parents=True, exist_ok=True)
spec = json.loads((here / "calibration.json").read_bytes())
for name, row in spec.items():
    path = row["path"]
    source = (root / "result/reproduction" / Path(path).name) if path.startswith("generated/") else worker / path
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != row["sha256"]:
        raise ValueError(name)
    dest = name + ".lean"
    row["path"] = dest
    (stage / dest).write_bytes(data)
runner = (worker / "local-balls/verify_modules.py").read_bytes()
if hashlib.sha256(runner).hexdigest() != "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("unexpected verifier")
(stage / "local-balls/verify_modules.py").write_bytes(runner)
(stage / "local-balls/kernel-inputs.json").write_text(json.dumps(spec))
subprocess.run([sys.executable, "-X", "utf8", "-I", str(stage / "local-balls/verify_modules.py"),
                str(Path(os.environ["W402_LEAN_BIN"]) / "lean.exe"), str(root / "result/calibration")], check=True)
