"""Generate ordinary original-geometry proof modules and their exact historical corollaries."""
import hashlib
import json
from pathlib import Path
import runpy
import sys

packet = Path(sys.argv[1]).resolve()
name = sys.argv[2]
destination = Path(sys.argv[3]).resolve()
spec = json.loads((packet / "kernel-input.json").read_bytes())
record = json.loads((packet / "direct-replay.json").read_bytes())
raw = (packet / "original.u16").read_bytes()
assert spec["name"] == name == record["id"]
assert hashlib.sha256(raw).hexdigest() == record["raw_sha256"] == spec["ordinal_sha256"]
assert len(raw) == 2 * record["checked"]["nodes"]
generator = packet.parents[1] / "lean" / "exact87" / "generate.py"
manifest = runpy.run_path(str(generator))["generate"](name, record, raw, destination)
module = "W117Strengthened" + name
source = ("import " + manifest["modules"][-1] + "\n\n").encode() + (packet / "Historical.lean.in").read_bytes()
(destination / (module + ".lean")).write_bytes(source)
manifest["modules"].append(module)
manifest["source_files"][module] = hashlib.sha256(source).hexdigest()
(destination / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(name, manifest["independently_checked_nodes"], manifest["cuts"], len(manifest["modules"]), flush=True)
