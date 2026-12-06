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
endpoint = int(os.environ["ENDPOINT"])
assert endpoint in (3, 4)
root = "OeisA247824.conjecture_2.R2"
original_parent = root + ".H4.R1.H1.R1"
published = original_parent + ".H4.R1"
direct_parent = published + f".H{endpoint}.R1"
parent_blobs = {3: "188f65983b96db3613317e80dfa6f26ff10e2e20",
                4: "58259404c898148cc8ff9c4b7ca1b8c72705f553"}
chain = [(root, None), (root + ".H4.R1", None),
         (original_parent, "ef16c23edab3e656240a53630b59f6b570b7de88"),
         (published, "1f55277f63deb7338ca87b396d3861d9edc8fc45"),
         (direct_parent, parent_blobs[endpoint])]
if os.environ.get("W844_PREWARM_INTERVAL") == "1":
    interval_parents = {3: "9783c7f920508377af265119ab185438868ffa79",
                        4: "dd91ffe3e8c7310ffdad032d5ad957592ac75e78"}
    chain.append((direct_parent + ".H3.R1", interval_parents[endpoint]))
if os.environ.get("W844_FIRST_WINDOW_PIECE") in {"1", "2", "3", "4"}:
    chain.append((direct_parent + ".H3.R1.H1.R1", "e794dde01d73153569a830e785fd8c721f2929c2"))
if os.environ.get("W844_VERIFIED_FORK") == "1":
    # The public replay checks all five new reductions in their own right.
    chain = chain[:3]
record = {"endpoint": endpoint, "candidate_included": False, "predecessors": {}}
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
last_parent = chain[-1][0]
module = "OMAReductions.R_" + last_parent.replace(".", "_")
command = ["lake", "build", module]
record["command"] = command
with (results / "prewarm.stdout").open("wb") as out, (results / "prewarm.stderr").open("wb") as err:
    completed = subprocess.run(command, cwd=formal, stdout=out, stderr=err)
record["exit"] = completed.returncode
olean = formal / ".lake/build/lib/lean" / ("OMAReductions/R_" + last_parent.replace(".", "_") + ".olean")
record["olean"] = str(olean.relative_to(formal))
record["olean_sha256"] = hashlib.sha256(olean.read_bytes()).hexdigest() if olean.is_file() else None
(results / "prewarm.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
print(json.dumps(record), flush=True)
if completed.returncode or not record["olean_sha256"]:
    for filename in ("prewarm.stdout", "prewarm.stderr"):
        print((results / filename).read_text(encoding="utf-8", errors="replace")[-9000:], file=sys.stderr)
    raise SystemExit(completed.returncode or 1)
