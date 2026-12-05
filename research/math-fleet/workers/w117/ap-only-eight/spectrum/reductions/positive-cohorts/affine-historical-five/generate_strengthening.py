"""Generate the original 278-cell Lean checker and five certified signed case corollaries."""
import hashlib
import json
from pathlib import Path
import runpy
import sys

packet = Path(sys.argv[1]).resolve()
name = sys.argv[2]
output = Path(sys.argv[3]).resolve()
spec = json.loads((packet / "kernel-input.json").read_bytes())
assert name == spec["name"]
raw = (packet / "original-seven.u16").read_bytes()
assert hashlib.sha256(raw).hexdigest() == spec["ordinal_sha256"]
evidence = json.loads((packet / "evidence.json").read_bytes())
source = evidence["original"]
receipt = dict(id=name, guard=source["positive"], checked=source["replay"],
               raw_sha256=source["sha256"], formula_sha256=evidence["original_formula_sha256"])
generate = runpy.run_path(str(packet.parents[1] / "lean" / "exact87" / "generate.py"))["generate"]
result = generate(name, receipt, raw, output)
top = result["modules"][-1]
module = "W117Strengthened" + name
corollaries = (packet / "HistoricalFive.lean.in").read_bytes()
body = ("import " + top + "\n\n").encode() + corollaries
(output / (module + ".lean")).write_bytes(body)
result["modules"].append(module)
result["source_files"][module] = hashlib.sha256(body).hexdigest()
(output / "source-manifest.json").write_text(json.dumps(result, indent=2) + "\n")
print(name, result["independently_checked_nodes"], result["cuts"], len(result["modules"]), flush=True)
