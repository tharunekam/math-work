"""Export complete actual UTF-8 evidence without claiming native proof acceptance.

The complete artifact separately retains binary native objects. Every selected
text file is bound by raw bytes/SHA256. This transport uses deterministic gzip
and base64; its envelope binds the exact compressed and uncompressed payloads.
"""
import argparse
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import sys

SESSION = "sess-20261214-0559-qx4d"

def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--stage", choices=("prepared", "complete"), required=True)
    args = parser.parse_args()
    root = args.output.resolve(strict=True)
    files, excluded = [], []
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(root).as_posix()
        if rel.startswith("exports/"):
            continue
        if path.is_symlink() or not path.resolve().is_relative_to(root):
            raise RuntimeError("Unexpected evidence symlink: " + rel)
        data = path.read_bytes()
        entry = {"path": rel, **binding(data)}
        if path.name.endswith((".olean", ".olean.private", ".olean.server", ".ilean", ".ir")):
            excluded.append({**entry, "reason": "native_object_retained_in_complete_artifact"})
            continue
        try:
            data.decode("utf-8")
        except UnicodeDecodeError:
            excluded.append({**entry, "reason": "non_utf8_retained_in_complete_artifact"})
            continue
        files.append({**entry, "base64": base64.b64encode(data).decode("ascii")})
    payload = {
        "schema": "e1052-row701-complete-text-export-v1",
        "session": SESSION, "stage": args.stage,
        "exported_utc": datetime.now(timezone.utc).isoformat(),
        "native_acceptance_inferred": False,
        "files": files, "binary_artifact_entries": excluded,
    }
    raw = (json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n").encode()
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    encoded = base64.b64encode(compressed).decode("ascii")
    width = 12000
    parts = [encoded[i:i+width] for i in range(0, len(encoded), width)]
    envelope = {
        "schema": "e1052-row701-text-transport-v1",
        "stage": args.stage, "encoding": "gzip+base64",
        "payload": binding(raw), "compressed": binding(compressed),
        "parts": len(parts), "chunk_characters": width,
        "files": len(files), "binary_entries": len(excluded),
        "native_acceptance_inferred": False,
    }
    target = root / "exports" / args.stage
    target.mkdir(parents=True, exist_ok=False)
    (target / "payload.json.gz").write_bytes(compressed)
    (target / "envelope.json").write_text(json.dumps(envelope, indent=2, sort_keys=True) + "\n")
    print("ROW701_TEXT_EXPORT_BEGIN " + json.dumps(envelope, sort_keys=True), flush=True)
    for index, part in enumerate(parts):
        print("ROW701_TEXT_EXPORT_CHUNK " + json.dumps(
            {"stage": args.stage, "index": index, "data": part}, sort_keys=True), flush=True)
    print("ROW701_TEXT_EXPORT_END " + json.dumps(envelope, sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
