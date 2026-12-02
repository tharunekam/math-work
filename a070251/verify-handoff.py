#!/usr/bin/env python3
"""Verify the exact archived payloads, not mathematical correctness or live acceptance."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent.parent
records = json.loads((root / "a070251/archive-payload-index.json").read_text())
errors = []
for item in records:
    p = root / item["path"]
    try:
        data = p.read_bytes()
    except OSError as exc:
        errors.append(f"{item['path']}: {exc}")
        continue
    digest = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
    if len(data) != item["bytes"] or digest != item["git_blob_sha1"]:
        errors.append(f"{item['path']}: original blob or length mismatch")

if errors:
    raise SystemExit("\n".join(errors))
print(f"PASS: {len(records)} original payload files match their recorded Git blob hashes and sizes.")
print("Original manifests are preserved; review and run the pinned proof verification when a new gate requires it.")
