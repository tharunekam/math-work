"""Rebuild the 19 packets and check the independent Lean decoder fixtures."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
STAGE = Path(sys.argv[1]).resolve()
(STAGE / "local-balls").mkdir(parents=True, exist_ok=True)
generated = STAGE / "generated"
process = subprocess.run(["node", str(HERE / "build.mjs"), str(generated)], check=True,
                         stdout=subprocess.PIPE)
actual = json.loads(process.stdout)
expected = json.loads((HERE / "orders.json").read_bytes())
if actual != expected:
    raise RuntimeError("The reconstructed physical programs differ from the frozen inputs")
def sha(data):
    return hashlib.sha256(data).hexdigest()
spec = json.loads((HERE / "kernel-inputs.json").read_bytes())
for name, entry in spec.items():
    data = (WORKER / entry["path"]).read_bytes()
    if sha(data) != entry["sha256"]:
        raise ValueError(name)
    (STAGE / (name + ".lean")).write_bytes(data)
    entry["path"] = name + ".lean"
for row in actual:
    name = "Codec" + str(row["order"]).zfill(2)
    data = (generated / (name + ".lean")).read_bytes()
    exports = re.findall(r"^#print axioms (\S+)$", data.decode(), flags=re.MULTILINE)
    if sha(data) != row["codec_sha256"] or len(exports) != row["codec_exports"]:
        raise ValueError(name)
    spec[name] = dict(path="generated/" + name + ".lean", sha256=sha(data),
                      imports=["WireStream"], exports=exports, timeout_seconds=900)
if sum(row["codec_exports"] for row in actual) != 144:
    raise ValueError("wrong fixture count")
runner = (WORKER / "local-balls/verify_modules.py").read_bytes()
if sha(runner) != "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("unexpected verifier")
(STAGE / "local-balls/verify_modules.py").write_bytes(runner)
(STAGE / "local-balls/kernel-inputs.json").write_text(json.dumps(spec, indent=2) + "\n")
(STAGE / "reproduction.json").write_bytes(process.stdout)
