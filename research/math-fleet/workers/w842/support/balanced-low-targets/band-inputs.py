"""List the (target, total) pairs left by the balanced four-role construction."""
from pathlib import Path
from math import isqrt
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
    # Later bands also inherit the uniform triangular-interval theorem.
    if m >= 3021:
        k = (1+isqrt(8*m+1))//2+1
        upper = k*(k+1)//2 - 2*(3*k//4) + 1
        if k >= 74 and (k%2 == 0 or k%3 == 0 or m <= upper):
            prior.add(m)
    if m not in prior:
        jobs.append({"target": m, "totals": sorted(verify["exceptions"](m, expanded=m >= 3021))})
        verify["choose"].cache_clear()
print(json.dumps(jobs, separators=(",", ":")))
