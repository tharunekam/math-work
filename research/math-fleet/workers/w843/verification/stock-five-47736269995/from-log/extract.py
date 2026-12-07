"""Recover the original one-line checker receipts printed by the stock driver's cat."""
from pathlib import Path
import hashlib
import json
import re
import sys

source = Path(sys.argv[1])
destination = Path(sys.argv[2])
destination.mkdir(parents=True, exist_ok=True)
log = source.read_bytes()
expected = "62f1bcbc2798cc635895f02414f47af6e2b7999088d7b791a37851028b527f2b"
if hashlib.sha256(log).hexdigest() != expected:
    raise ValueError("original decoded GitHub job log differs")
files = {}
for line in log.decode("utf-8").splitlines():
    match = re.fullmatch(r"\d{4}-\d\d-\d\dT[^ ]+Z (\{.*\})", line)
    if match is None:
        continue
    try:
        result = json.loads(match[1])
    except ValueError:
        continue
    if "verdict" not in result or "file" not in result:
        continue
    target = result["file"]
    if target == "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean":
        name = "Reduction"
    else:
        found = re.fullmatch(
            r"proofs/Erdos687\.erdos_687\.parts\.iii\.R3\.H1\.R1\.H1\.R2\.(H[1-4])\.lean",
            target,
        )
        if found is None:
            continue
        name = found[1]
    if name in files:
        raise ValueError("multiple original receipts for " + name)
    raw = (match[1] + "\n").encode("utf-8")
    (destination / (name + "-verdict.json")).write_bytes(raw)
    files[name] = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
                   "verdict": result["verdict"]}
if set(files) != {"Reduction", "H1", "H2", "H3", "H4"}:
    raise ValueError("missing original one-line verdict")
print(json.dumps(files, indent=2))
