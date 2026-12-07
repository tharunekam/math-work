"""Authenticate eligibility for the exact solo retry under upstream df67a5ed."""
import hashlib
import json
import os
from pathlib import Path
import subprocess


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


root = Path("work/research/math-fleet/workers/w844")
original = root / "bounded/verification/47711603354-1-exact-middle-4-H1.json"
raw = original.read_bytes()
assert git_blob(raw) == os.environ["W844_PRIOR_RESOURCE_BLOB"]
evidence = json.loads(raw)
assert str(evidence["workflow_run"]) == "47711603354"
files = evidence["files"]
assert json.loads(files["command.json"])["env"]["CHECK_MEM"] == "6G" and "cap.ok" in files
assert "Memory cgroup out of memory: Killed process" in files["stock-memory-journal.txt"]
assert "(lean)" in files["stock-memory-journal.txt"]
row = json.loads(files["source-blobs.json"])[-1]
assert row["path"] == os.environ["PROOF"]
assert row["git_blob"] == "706e9cb9caff1935aae468e0b47f10d5cfe545c3"
candidate = (Path("work") / row["source_path"]).read_bytes()
assert git_blob(candidate) == row["git_blob"]
assert hashlib.sha256(candidate).hexdigest() == row["sha256"] and len(candidate) == row["bytes"]

for name, blob in {
    "batch_check.sh": "7e305f3dd83486d72eb8052eb88374ada2a3b584",
    "batch_lib.sh": "6cd2851e87fed70256c34d3c87d81e4dba11c6c6",
}.items():
    assert git_blob((Path("canonical/tools") / name).read_bytes()) == blob
print(json.dumps({"original_run": evidence["workflow_run"], "original_resource": "6G",
                  "source": row, "upstream": os.environ["BASE"]}, indent=2))
