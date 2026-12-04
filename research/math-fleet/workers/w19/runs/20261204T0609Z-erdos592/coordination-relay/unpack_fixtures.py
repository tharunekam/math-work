"""Restore the four archived offline binaries; refuse path and hash mismatches."""
import base64
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FILES = {"tests/fixtures/agent_claims.py.gz", "tests/fixtures/operations.json.gz",
         "tests/fixtures/legacy.json.gz", "tests/diagnostic-receipt.json.gz"}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    source = json.loads((ROOT / "fixtures.bundle.json").read_text())
    if set(source["files"]) != FILES:
        raise ValueError("unexpected fixture file set")
    for path, row in source["files"].items():
        archive = base64.b64decode(row["base64"], validate=True)
        if digest(archive) != row["gzip_sha256"]:
            raise ValueError("archive hash differs: " + path)
        raw = gzip.decompress(archive)
        if len(raw) != row["raw_bytes"] or digest(raw) != row["raw_sha256"]:
            raise ValueError("raw fixture differs: " + path)
        git_id = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if git_id != row["git_blob"]:
            raise ValueError("Git blob differs: " + path)
        target = ROOT / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            if target.read_bytes() != archive:
                raise ValueError("existing fixture differs: " + path)
        else:
            with target.open("xb") as f:
                f.write(archive)
    print("Verified and restored", len(FILES), "offline fixtures")


if __name__ == "__main__":
    main()
