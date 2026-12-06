"""Stage the ten unchanged canonical prerequisites of W114's witness relation."""
import hashlib
import json
from pathlib import Path
import re

WORKER = Path("work/research/math-fleet/workers/w406/positive")
FORMAL = Path("formal")
OUTPUT = Path("results")
ROWS = json.loads((WORKER / "priority/canonical-0401.json").read_text(encoding="utf-8"))["canonical_ancestors"]
SOURCE = Path("stream-source/research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development")


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()


target = FORMAL / "OMAReductions"
target.mkdir(exist_ok=True)
sources = {}
for row in ROWS:
    original = Path("canonical") / row["path"]
    data = original.read_bytes()
    assert blob(data) == row["blob"], original
    name = "R_" + re.sub("[^A-Za-z0-9]", "_", original.stem) + ".lean"
    (target / name).write_bytes(data)
    sources[row["path"]] = row["blob"]
config = FORMAL / "lakefile.toml"
text = config.read_text(encoding="utf-8")
assert 'name = "OMAReductions"' not in text
with config.open("a", encoding="utf-8", newline="\n") as handle:
    handle.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
module = (SOURCE / "LocalRule.lean").read_text(encoding="utf-8").splitlines()[0].removeprefix("import ")
assert (FORMAL / (module.replace(".", "/")+".lean")).is_file()
(OUTPUT / "last-canonical-import.txt").write_text(module+"\n",encoding="utf-8")
for name in ("LocalRule", "OneStep", "WitnessDerives"):
    path = SOURCE / (name + ".lean")
    sources["W114/"+path.name] = blob(path.read_bytes())
for name in ("Forced383", "ForcedPath", "HorizonFreePrice", "Optimal383"):
    path = WORKER / "prime61" / (name + ".lean")
    sources["W406/"+path.name] = blob(path.read_bytes())
(OUTPUT / "source-hashes.json").write_text(json.dumps(sources,indent=2)+"\n",encoding="utf-8")
