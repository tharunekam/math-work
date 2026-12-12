#!/usr/bin/env python3
"""Reconstruct and verify the exact original artifact ZIP without a shell."""
import argparse
import hashlib
import json
import os
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new ZIP file to create")
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    manifest = json.loads((packet / "archive-parts/manifest.json").read_bytes())
    if manifest["format"] != "sha256-split-zip-v1":
        raise ValueError("Unsupported multipart format")
    destination = args.destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise FileExistsError(destination)
    temporary = destination.with_name(destination.name + ".partial")
    whole = hashlib.sha256()
    total = 0
    created = False
    try:
        with temporary.open("xb") as output:
            created = True
            for index, part in enumerate(manifest["parts"], 1):
                expected = "archive-parts/part-" + str(index).zfill(4) + ".bin"
                if part["path"] != expected:
                    raise ValueError("Noncanonical or unordered part path")
                source = packet / expected
                if source.is_symlink() or not source.is_file():
                    raise ValueError("Part must be a regular file")
                part_hash = hashlib.sha256()
                count = 0
                with source.open("rb") as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        output.write(block)
                        part_hash.update(block)
                        whole.update(block)
                        count += len(block)
                if count != part["bytes"] or part_hash.hexdigest() != part["sha256"]:
                    raise ValueError("Part size or SHA-256 mismatch: " + expected)
                if count > manifest["part_bytes"]:
                    raise ValueError("Part exceeds the declared chunk size")
                total += count
            if total != manifest["archive_bytes"] or whole.hexdigest() != manifest["archive_sha256"]:
                raise ValueError("Complete ZIP size or SHA-256 mismatch")
            output.flush()
            os.fsync(output.fileno())
        # The exclusive hard-link creation cannot overwrite an existing file.
        # Both names have the same parent and therefore lie on one filesystem.
        os.link(temporary, destination)
        temporary.unlink()
        created = False
    finally:
        if created and temporary.exists():
            temporary.unlink()
    print(json.dumps({"destination": str(destination), "bytes": total,
                      "sha256": whole.hexdigest(), "parts": len(manifest["parts"])}))


if __name__ == "__main__":
    main()
