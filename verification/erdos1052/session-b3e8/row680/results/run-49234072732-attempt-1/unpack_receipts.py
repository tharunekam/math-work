#!/usr/bin/env python3
"""Unpack and hash-check the exact retained text receipts; never run Lean."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="New, nonexistent destination")
args = parser.parse_args()
packet = json.loads(Path(__file__).with_name("full-text-receipts.json").read_text())
if packet["omitted"]:
    raise RuntimeError("Packet has omitted evidence")
if args.output.exists():
    raise RuntimeError("Refusing to overwrite an existing destination")
prepared = []
for name, item in packet["files"].items():
    rel = PurePosixPath(name)
    if rel.is_absolute() or ".." in rel.parts or str(rel) != name:
        raise RuntimeError("Unsafe evidence path")
    raw = item["text"].encode("utf-8")
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"] or blob != item["git_blob"]:
        raise RuntimeError("Evidence digest mismatch: " + name)
    prepared.append((rel, raw))
args.output.mkdir(parents=True)
for rel, raw in prepared:
    target = args.output.joinpath(*rel.parts)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
print(json.dumps({"status": "EXACT_TEXT_RECEIPTS_VERIFIED", "files": len(prepared), "new_Lean_execution": False}))
