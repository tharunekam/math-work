#!/usr/bin/env python3
"""Verify every original checkpoint payload without modifying any files."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent / "checkpoint"
manifest = json.loads((root / "MANIFEST.json").read_text(encoding="utf-8"))
expected = {entry["path"]: entry for entry in manifest["files"]}
assert len(expected) == 17, "unexpected manifest inventory"
actual = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
assert actual == set(expected) | {"MANIFEST.json"}, (actual - set(expected) - {"MANIFEST.json"}, set(expected) - actual)
for name, item in expected.items():
    raw = (root / name).read_bytes()
    assert len(raw) == item["bytes"], f"size mismatch: {name}"
    assert hashlib.sha256(raw).hexdigest() == item["sha256"], f"SHA-256 mismatch: {name}"
    print(f"OK {name} ({len(raw)} bytes)")
assert hashlib.sha256((root / "MANIFEST.json").read_bytes()).hexdigest() == "515857c17882eb12834e1b00fb48c0d0f2536b9c87950e8007c2d2a68b2e74ac", "manifest hash mismatch"
print("PASS: 17 payloads and original manifest")
