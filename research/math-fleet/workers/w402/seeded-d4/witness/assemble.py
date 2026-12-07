"""Rebuild the registered theorem from its exact source-hashed modules."""
from pathlib import Path
import hashlib
import json
import re
import sys

here = Path(__file__).resolve().parent
worker = here.parents[1]
manifest = json.loads((here / "manifest.json").read_bytes())
blocks = []
for row in manifest["modules"]:
    raw = (worker / row["path"]).read_bytes()
    if len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError("source identity differs for " + row["name"])
    source = raw.decode("utf-8")
    body = "\n".join(line for line in source.splitlines() if not line.startswith(("import ", "#print axioms ")))
    blocks.append(body.strip().replace("/-!", "/-"))
imports = ["import " + manifest["required_import"]]
imports += ["import " + name for name in manifest["external_imports"]]
registered = (here / "registered.lean.in").read_text(encoding="utf8").strip()
source = "\n".join(imports + ["", "/-! A registered distance-four marked graph proved by a tree of explicitly checked cycle witnesses. -/", "", "\n\n".join(blocks), "", registered, ""])
raw = source.encode("utf-8")
if bytes(raw) != (here / "candidate.lean").read_bytes() or hashlib.sha256(raw).hexdigest() != manifest["sha256"] or len(raw) != manifest["bytes"] or len(raw) > 524288:
    raise ValueError("registered candidate does not reproduce")
if re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b", source):
    raise ValueError("unexpected proof directive")
if len(sys.argv) > 1:
    Path(sys.argv[1]).write_bytes(raw)
print(json.dumps({"path":manifest["path"],"sha256":manifest["sha256"],"bytes":len(raw)}))
