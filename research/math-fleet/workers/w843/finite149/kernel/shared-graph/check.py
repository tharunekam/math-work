"""Replay three immutable graph modules using the same unmodified strict checker."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
model = json.loads((here / "sources.json").read_bytes())
out = Path(sys.argv[1]).resolve()
src = out / "sources"
src.mkdir(parents=True, exist_ok=True)
audit = {}
for name, record in model["files"].items():
    source = here / (name + ".lean")
    data = source.read_bytes()
    git_id = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if len(data) != record["bytes"] or git_id != record["git_blob"] or sha256(data).hexdigest() != record["sha256"]:
        raise ValueError("frozen graph input differs: " + name)
    audit[name] = record["decls"]
    shutil.copyfile(source, src / source.name)
(src / "audit.json").write_text(json.dumps(audit))
(src / "modules.txt").write_text("\n".join(audit) + "\n")
checker = here.parents[2] / "finite-next/check.py"
command = [sys.executable, "-I", str(checker), str(src), str(out / "objects"),
           str(out / "receipts"), str(src / "audit.json")]
run = subprocess.run(command)
(out / "exit.json").write_text(json.dumps({"command":command, "exit":run.returncode}) + "\n")
if run.returncode:
    raise SystemExit(run.returncode)
record = json.loads((out / "receipts/success.json").read_bytes())
if record != {"modules":3,"theorems":12,"exit":0}:
    raise ValueError("original graph kernel receipt differs")
for name in audit:
    if not (out / "objects" / (name + ".olean")).stat().st_size:
        raise ValueError("empty graph output")
print("W402_MASKPATHS_ACCEPTED", json.dumps(record))
