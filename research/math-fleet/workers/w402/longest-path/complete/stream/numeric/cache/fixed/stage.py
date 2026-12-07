"""Reconstruct the complete source, then prepare source-hashed stock Lean jobs."""
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

worker = Path(sys.argv[1]).resolve()
stage = Path(sys.argv[2]).resolve()
here = Path(__file__).resolve().parent
stage.mkdir(parents=True, exist_ok=True)
(stage / "local-balls").mkdir(exist_ok=True)
with (stage / "regeneration.json").open("wb") as log:
    subprocess.run(["node", str(here / "assemble.mjs"), str(stage)], stdout=log, check=True)
for script in ["replay.mjs", "adjacency-cost.mjs", "pruning/last-neighbors.mjs",
               "pruning/partitions.mjs", "../compare-maps.mjs"]:
    with (stage / (Path(script).stem + ".json")).open("wb") as log:
        subprocess.run(["node", str(here / script)], stdout=log, check=True)

pins = json.loads((here / "kernel-inputs.json").read_bytes())
candidate = (here / "candidate.lean").read_bytes()
assert len(candidate) == pins["candidate"]["complete_utf8_bytes"]
assert hashlib.sha256(candidate).hexdigest() == pins["candidate"]["sha256"]
executor = (worker / "local-balls/verify_modules.py").read_bytes()
assert hashlib.sha1(b"blob " + str(len(executor)).encode() + b"\0" + executor).hexdigest() == "fa11c9467f3f6fd4de9623065566a78c1806f903"
(stage / "local-balls/verify_modules.py").write_bytes(executor)
manifest = {}
def bind(name, source, spec):
    raw = source.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == spec["sha256"], name
    exports = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.]+)", raw.decode(), re.M)
    assert exports == spec["exports"], (name, exports, spec["exports"])
    destination = stage / (name + ".lean")
    if source != destination:
        shutil.copyfile(source, destination)
    manifest[name] = dict(path=destination.name, sha256=spec["sha256"],
                          imports=spec["imports"], exports=exports,
                          timeout_seconds=900 if name.startswith("Packet") else 420)
for name, spec in pins["modules"].items():
    if name != "FixedFinal":
        bind(name, worker / spec["path"], spec)
for name, spec in pins["ground"].items():
    bind(name, stage / (name + ".lean"), spec)
spec = pins["modules"]["FixedFinal"]
bind("FixedFinal", worker / spec["path"], spec)
seen = set()
for name, entry in manifest.items():
    for dep in entry["imports"]:
        if dep in manifest:
            assert dep in seen, (name, dep)
    seen.add(name)
(stage / "local-balls/kernel-inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(f"{len(manifest)} modules, {sum(len(row['exports']) for row in manifest.values())} axiom audits", flush=True)
