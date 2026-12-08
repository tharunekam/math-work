"""List the (target, total) pairs left by the balanced four-role construction."""
from pathlib import Path
import hashlib
import json
import runpy
import sys

root = Path(__file__).resolve().parent
verify = runpy.run_path(str(root / "verify.py"))
roster = (root.parents[1] / "paired/affine-grid/all-c-targets-2656.json").read_bytes()
prior = set(json.loads(roster))
digest = hashlib.sha1(b"blob " + str(len(roster)).encode() + b"\0" + roster).hexdigest()
if digest != "61a6bde9344404958945f3eac4ae14c9ea51ddf7":
    raise ValueError("wrong source for earlier explicit targets")

first, last = map(int, sys.argv[1:])
if not 1678 <= first <= last:
    raise ValueError("invalid target range")
k = 4
while k * (k - 1) // 2 - 8 <= last:
    t = k * (k - 1) // 2
    left = -8 if k >= 33 else (-2 if k >= 5 else 0)
    prior.update(range(t + left, t + 4))
    k += 1
jobs = []
for m in range(first, last + 1):
    if m not in prior:
        jobs.append({"target": m, "totals": sorted(verify["exceptions"](m))})
        verify["choose"].cache_clear()
print(json.dumps(jobs, separators=(",", ":")))
