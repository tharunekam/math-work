"""Prepare the canonical reduction modules shared by the full eight-count proof."""
import hashlib
import json
import os
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
ws = Path(os.environ["GITHUB_WORKSPACE"])
canonical = ws / "canonical"
formal = ws / "formal"
work = ws / "work"
out = ws / "results" / "absolute-bounds"
out.mkdir(parents=True, exist_ok=True)
spec = json.loads((here / "sources.json").read_text(encoding="utf-8"))
earlier = json.loads((here / "canonical-proofs.json").read_text(encoding="utf-8"))
canonical_base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=canonical, text=True).strip()
assert canonical_base == os.environ["BASE"]
root = "reductions/OeisA247824.conjecture_2.R2"
canonical_paths = [root + ".lean", root + ".H4.R1.lean", root + ".H4.R1.H1.R1.lean"]
sources = []
known = {row["target"]: row["blob"] for row in earlier["prerequisites"]}
known[spec["canonical_prerequisite"]["path"]] = spec["canonical_prerequisite"]["blob"]
for target in canonical_paths:
    git_blob = subprocess.check_output(["git", "rev-parse", canonical_base + ":" + target],
                                       cwd=canonical, text=True).strip()
    if target in known:
        assert git_blob == known[target], (target, git_blob)
    sources.append((target, canonical / target, git_blob))
for row in spec["reductions"]:
    sources.append((row["target"], work / row["source"], row["blob"]))

library = formal / "OMAReductions"
library.mkdir(exist_ok=True)
modules = []
for target, path, blob in sources:
    code = path.read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(code)).encode("ascii") + b"\0" + code).hexdigest()
    assert digest == blob, (target, digest, blob)
    name = "R_" + Path(target).stem.replace(".", "_")
    module = "OMAReductions." + name
    (library / (name + ".lean")).write_bytes(code)
    modules.append({"target": target, "module": module, "blob": blob})

lakefile = formal / "lakefile.toml"
if 'name = "OMAReductions"' not in lakefile.read_text(encoding="utf-8"):
    with lakefile.open("a", encoding="utf-8") as stream:
        stream.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                     'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')

# Each interval reduction imports its original endpoint and the shared parent.
first_split = root + ".H4.R1.H1.R1.H4.R1"
terminal_paths = {first_split + ".H" + str(endpoint) + ".R1.H3.R1.lean" for endpoint in (3, 4)}
ends = [r["module"] for r in modules if r["target"] in terminal_paths]
assert len(ends) == 2 and len(modules) == 8
command = ["lake", "build", *ends]
with (out / "prepare.log").open("wb") as stream:
    result = subprocess.run(command, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
for row in modules:
    obj = formal / ".lake/build/lib/lean" / (row["module"].replace(".", "/") + ".olean")
    row["olean_sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None
(out / "prepared.json").write_text(json.dumps({"canonical_base": canonical_base, "command": command,
    "exit": result.returncode, "modules": modules}, indent=2) + "\n", encoding="utf-8")
result.check_returncode()
assert all(row["olean_sha256"] for row in modules)
