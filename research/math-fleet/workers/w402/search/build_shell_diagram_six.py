"""Move the finite search definitions into the two proofs that use them."""
from pathlib import Path
import hashlib
import json
import sys

worker, output = (Path(name).resolve() for name in sys.argv[1:])
plan = json.loads((worker / "checker/shell-diagram-six.json").read_bytes())
sources = []
for item in plan["original_inputs"]:
    raw = (worker / item["source"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != item["sha256"]:
        raise ValueError("original marked graph source changed: " + item["path"])
    sources.append(raw.decode("utf8"))

imports, root = sources[0].split("\n", 1)
if root.count("namespace OMA.R_") != 1:
    raise ValueError("expected one registered reduction")
helpers, reduction = root.split("namespace OMA.R_", 1)
heading = "/-! Split the distance-six case on the presence of the displayed twelve-vertex marked graph. -/"
results = [imports + "\n\n" + heading + "\n\nnamespace OMA.R_" + reduction]
for leaf in sources[1:]:
    parent, contents = leaf.split("\n", 1)
    results.append(parent + "\n" + helpers + contents)

for item, source in zip(plan["variants"]["partition"], results, strict=True):
    raw = source.encode("utf8")
    if len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"]:
        raise ValueError("reconstructed graph partition changed: " + item["path"])
    dest = output / item["source"]
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)

for item in plan["prior_signed_reductions"]:
    dest = output / item["source"]
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.symlink_to(worker / item["source"])

(output / "checker").mkdir()
(output / "checker/d6-interface-stock.json").write_bytes((worker / "checker/shell-diagram-six.json").read_bytes())
