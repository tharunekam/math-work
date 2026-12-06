"""Append one independently verified representative without overwriting another worker commit."""
from hashlib import sha256
import json
from pathlib import Path
import os
import subprocess
import sys
import time

BRANCH = "research/math-fleet/w843"
BASE = "research/math-fleet/workers/w843/finite109"
checkout = Path.cwd()
label = sys.argv[1]
if label not in {"00", "01", "03", "10", "11", "12", "13", "14"}:
    raise ValueError("unknown representative")
b, c = map(int, label)
candidate = json.loads(Path(sys.argv[2]).read_bytes())
receipt = json.loads(Path(sys.argv[3]).read_bytes())
if candidate["cutoff"] != 109 or candidate["length"] != 312 or len(candidate["profiles"]) != 1:
    raise ValueError("invalid single-profile search")
row = candidate["profiles"][0]
if row["profile"] != [0, b, c] or receipt["verified_profile"] != row["profile"]:
    raise ValueError("mismatched identity")
if receipt["complete_upper_bound"] or receipt["proof"]["least_margin"] < 1 or receipt["lower_interior_checks"] != 311:
    raise ValueError("invalid individual certificate")
raw = (json.dumps(row, separators=(",", ":")) + "\n").encode()
receipt.update(search_commit=os.environ["GITHUB_SHA"], run=int(os.environ["GITHUB_RUN_ID"]),
               bytes=len(raw), sha256=sha256(raw).hexdigest())
values = {f"{BASE}/profiles/{label}.json": raw,
          f"{BASE}/receipts/{label}.json": (json.dumps(receipt, indent=2) + "\n").encode()}
def git(*args, capture=False, required=True):
    return subprocess.run(["git", *args], cwd=checkout, text=True, capture_output=capture, check=required)
git("config", "user.name", "math-fleet W843")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
for attempt in range(12):
    git("fetch", "--no-tags", "--depth=2", "origin", "refs/heads/" + BRANCH)
    git("checkout", "--detach", "FETCH_HEAD")
    archive = checkout / next(iter(values))
    if archive.exists():
        if archive.read_bytes() != raw:
            raise ValueError("an existing profile differs")
        print("Identical profile already durable", label, receipt["sha256"], flush=True)
        break
    for name, value in values.items():
        target = checkout / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(value)
    git("add", "--", *values)
    git("commit", "-m", f"W843 Erdős 687: verify cutoff 109 profile {label}, {receipt['proof']['leaves']} strict leaves; full interval pending")
    pushed = git("push", "origin", "HEAD:refs/heads/" + BRANCH, required=False)
    if pushed.returncode == 0:
        print("Durable profile", label, receipt["sha256"], flush=True)
        break
    time.sleep(2 + attempt)
else:
    raise RuntimeError("worker ref kept changing")
