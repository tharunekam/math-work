"""Build an unchanged endpoint prerequisite before the canonical checker starts its timed submission."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

workspace = Path(os.environ["GITHUB_WORKSPACE"])
canonical = workspace / "canonical"
formal = workspace / "formal"
results = workspace / "results"
root = "OeisA247824.conjecture_2.R2"
direct_parent = root + ".H2.R1"
chain = [(root, None), (direct_parent, "3587af24ceed961c4b95d19f214bbf089f3fa1bb")]
record = {"candidate_included": False, "predecessors": {}}
library = formal / "OMAReductions"
library.mkdir(exist_ok=True)
lakefile = formal / "lakefile.toml"
configuration = lakefile.read_text(encoding="utf-8")
assert 'name = "OMAReductions"' not in configuration
with lakefile.open("a", encoding="utf-8") as handle:
    handle.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                 'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
for name, expected in chain:
    relative = "reductions/" + name + ".lean"
    source = canonical / relative
    data = source.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
    if expected is None:
        expected = subprocess.check_output(["git", "rev-parse", os.environ["BASE"] + ":" + relative],
                                           cwd=canonical, text=True).strip()
    assert blob == expected, (name, blob, expected)
    record["predecessors"][relative] = blob
    shutil.copyfile(source, library / ("R_" + name.replace(".", "_") + ".lean"))
module = "OMAReductions.R_" + direct_parent.replace(".", "_")
command = ["lake", "build", module]
record["command"] = command
with (results / "prewarm.stdout").open("wb") as out, (results / "prewarm.stderr").open("wb") as err:
    completed = subprocess.run(command, cwd=formal, stdout=out, stderr=err)
record["exit"] = completed.returncode
olean = formal / ".lake/build/lib/lean" / ("OMAReductions/R_" + direct_parent.replace(".", "_") + ".olean")
record["olean"] = str(olean.relative_to(formal))
record["olean_sha256"] = hashlib.sha256(olean.read_bytes()).hexdigest() if olean.is_file() else None
(results / "prewarm.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
print(json.dumps(record), flush=True)
if completed.returncode or not record["olean_sha256"]:
    for filename in ("prewarm.stdout", "prewarm.stderr"):
        print((results / filename).read_text(encoding="utf-8", errors="replace")[-9000:], file=sys.stderr)
    raise SystemExit(completed.returncode or 1)
