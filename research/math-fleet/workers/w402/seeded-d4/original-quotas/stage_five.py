"""Check the original computational base and stage the two new geometric lemmas."""
from pathlib import Path
import hashlib
import json
import re
import sys

worker = Path(__file__).resolve().parents[2]
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
harness = out / "local-balls"
harness.mkdir(exist_ok=True)


def pin(path, sha256):
    raw = (worker / path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != sha256:
        raise ValueError(f"source changed: {path}")
    return raw


def body(source):
    return "\n".join(line for line in source.splitlines()
                     if not line.startswith(("import ", "#print axioms "))).strip().replace("/-!", "/-")


def save(name, source, prerequisites, exports):
    raw = source.encode("utf-8")
    (out / (name + ".lean")).write_bytes(raw)
    spec[name] = {"path": name + ".lean", "sha256": hashlib.sha256(raw).hexdigest(),
                  "imports": prerequisites, "exports": exports, "timeout_seconds": 1800}


manifest = json.loads(pin("publication/interchange/manifest.json",
                          "379cd6ac2f437fe040710903660f28e87f86b27b0072f373f8d745125105c6f8"))
candidate = pin("publication/interchange/candidate.lean", manifest["sha256"]).decode()
local_names = {entry["name"] for entry in manifest["modules"]}
bodies = []
imports = set()
for entry in manifest["modules"]:
    source = pin(entry["path"], entry["sha256"]).decode()
    bodies.append(body(source))
    for name in re.findall(r"^import (\S+)$", source, re.M):
        if name not in local_names:
            if name != "Init" and not name.startswith("Mathlib."):
                raise ValueError("unknown import: " + name)
            imports.add(name)
    if entry["name"] == "OrientedMemo":
        break
else:
    raise ValueError("missing oriented program")
combined = "\n\n".join(bodies)
if candidate.count(combined) != 1:
    raise ValueError("proof base does not occur verbatim in the complete candidate")
base = "".join("import " + name + "\n" for name in sorted(imports)) + "\n" + combined
spec = {}
exports = ["W402.cycle_of_ring", "W402.OrientedMemo.check_impossible"]
save("FiveBoardBase", base + "\n\n" + "".join("#print axioms " + n + "\n" for n in exports), [], exports)
inputs = [
    ("FreshNeighbors", "seeded-d4/fresh-neighbors/FreshNeighbors.lean",
     "41d21f50047c44101f714b45a803e05d3e19353f4375a6b835d04e2ec9f66786", "EndpointCycles"),
    ("FiveBoardQuota", "seeded-d4/original-quotas/FiveBoardQuota.lean",
     "0d5c3a4d5c4749b5d74f4ebf8f29e7458eb307236e57fe1671c061798aa4f4d1", "OrientedMemo"),
]
for name, path, expected, dependency in inputs:
    source = pin(path, expected).decode()
    original_import = "import " + dependency + "\n"
    if not source.startswith(original_import) or source.count(original_import) != 1:
        raise ValueError("unexpected header: " + path)
    exports = re.findall(r"^#print axioms ([.\w]+)$", source, re.M)
    if len(exports) != 2:
        raise ValueError("unexpected exports: " + path)
    save(name, "import FiveBoardBase\n" + source[len(original_import):], ["FiveBoardBase"], exports)
(harness / "verify_modules.py").write_bytes(pin("local-balls/verify_modules.py",
    "88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94"))
(harness / "kernel-inputs.json").write_text(json.dumps(spec, indent=2) + "\n")
(out / "mathlib-imports.txt").write_text("\n".join(sorted(n for n in imports if n != "Init")) + "\n")
print(json.dumps(spec, indent=2))
