"""Rebuild both numerical interpreters and submit the frozen output to stock Lean."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[3]
stage = Path(sys.argv[1]).resolve()
(stage / "local-balls").mkdir(parents=True, exist_ok=True)
subprocess.run(["node", str(here / "fixture-inputs.mjs")], check=True)
encoded = stage / "generated"
replay = subprocess.check_output(["node", str(here / "build.mjs"), str(encoded)])
if json.loads(replay) != json.loads((here / "orders.json").read_bytes()):
    raise ValueError("physical program, source or wire digest changed")
(stage / "original-physical.json").write_bytes(replay)
manifest = json.loads((here / "kernel.json").read_bytes())
for name, row in manifest.items():
    raw = (here / row["path"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError(name)
    (stage / row["path"]).write_bytes(raw)
for entry in json.loads((here / "fixtures.json").read_bytes()):
    name = "Codec" + str(entry["order"]).zfill(2)
    manifest[name] = dict(path="generated/" + name + ".lean", sha256=entry["sha256"],
                          imports=["NumericStream"], exports=entry["exports"])
checker = (root / "local-balls/verify_modules.py").read_bytes()
if hashlib.sha256(checker).hexdigest() != "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("unrecognized kernel witness verifier")
(stage / "local-balls/verify_modules.py").write_bytes(checker)
(stage / "local-balls/kernel-inputs.json").write_text(json.dumps(manifest) + "\n")
