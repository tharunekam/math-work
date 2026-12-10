#!/usr/bin/env python3
"""Verify the immutable archive parts; optionally create a new archive file."""
from pathlib import Path
import argparse, hashlib, json, shutil
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
manifest = json.loads((root / "manifest.json").read_text())
whole = hashlib.sha256()
count = 0
part_results = []
for part in manifest["parts"]:
    path = root / part["file"]
    assert path.stat().st_size == part["bytes"], path
    git_hash = hashlib.sha1(f"blob {part['bytes']}\0".encode())
    part_hash = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(block)
            whole.update(block)
            git_hash.update(block)
            part_hash.update(block)
    assert git_hash.hexdigest() == part["git_blob"], path
    part_results.append({"file": part["file"], "sha256": part_hash.hexdigest()})
assert count == manifest["bytes"]
assert whole.hexdigest() == manifest["sha256"]
if args.output:
    with args.output.open("xb") as dest:
        for part in manifest["parts"]:
            with (root / part["file"]).open("rb") as stream:
                shutil.copyfileobj(stream, dest, 1024 * 1024)
    with args.output.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == manifest["sha256"]
print(json.dumps({"verified": True, "bytes": count, "sha256": whole.hexdigest(), "parts": part_results}, indent=2))
