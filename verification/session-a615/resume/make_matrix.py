"""Create finite, nonoverlapping job groups from exact regenerated indices."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--receipts", required=True, type=Path)
parser.add_argument("--indices", nargs="+", required=True, type=Path)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--group-size", type=int, default=2)
args = parser.parse_args()
if args.group_size < 1:
    raise ValueError("group size must be positive")
pack = json.loads(args.receipts.read_text())
raw = gzip.decompress(base64.b64decode(pack["gzip_base64"], validate=True))
if hashlib.sha256(raw).hexdigest() != pack["raw_sha256"]:
    raise ValueError("recovered receipt digest mismatch")
accepted = {}
for artifact in json.loads(raw).values():
    for entry in artifact["verified_modules"]:
        module = entry["module"]
        if module in accepted and accepted[module] != entry["receipt"]:
            raise ValueError("conflicting module " + module)
        accepted[module] = entry["receipt"]
jobs = []
masks = []
for path in args.indices:
    raw_index = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    index = json.loads(raw_index)
    mask = index["mask"]
    if mask in masks:
        raise ValueError("duplicate mask index")
    masks.append(mask)
    remaining = []
    for entry in index["bundles"]:
        module = entry["module"]
        if module in accepted:
            if entry["sha256"] != accepted[module]["source_sha256"]:
                raise ValueError("regenerated source mismatch for " + module)
        else:
            remaining.append(entry)
    for start in range(0, len(remaining), args.group_size):
        group = remaining[start:start + args.group_size]
        jobs.append({
            "mask": mask,
            "group": start // args.group_size,
            "modules": [entry["module"] for entry in group],
            "source_sha256": {entry["module"]: entry["sha256"] for entry in group},
            "work_nodes": sum(entry["work_nodes"] for entry in group),
            "original_index_sha256": hashlib.sha256(raw_index).hexdigest(),
        })
result = {
    "session_id": "sess-20261210-0059-a615",
    "source_run": 47716471019,
    "masks": masks,
    "group_size": args.group_size,
    "include": jobs,
    "remaining_modules": sum(len(job["modules"]) for job in jobs),
}
args.output.write_text(json.dumps(result, indent=2) + "\n")
