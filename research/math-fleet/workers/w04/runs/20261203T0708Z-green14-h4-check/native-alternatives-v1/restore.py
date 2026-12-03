"""Restore archived UTF-8 source and receipts, or just check their paths and hashes."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent


def check(data, expected, label):
    digest = hashlib.sha256(data).hexdigest()
    if len(data) != expected["bytes"] or digest != expected["sha256"]:
        raise ValueError(f"Size or SHA-256 mismatch for {label}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("destination", nargs="?", type=Path,
                    help="Optional output directory; omit to verify without writing")
    args = ap.parse_args()
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    count = 0
    for bundle in manifest["text_bundles"]:
        raw = (HERE / bundle["path"]).read_bytes()
        check(raw, bundle, bundle["path"])
        files = json.loads(raw)["files"]
        declared = {e["path"]: e for e in bundle["members"]}
        if set(files) != set(declared):
            raise ValueError("Bundle inventory mismatch")
        for name, text in files.items():
            path = PurePosixPath(name)
            if path.is_absolute() or ".." in path.parts or not path.parts:
                raise ValueError(f"Unexpected archive path: {name}")
            data = text.encode("utf-8")
            check(data, declared[name], name)
            if args.destination is not None:
                out = args.destination.joinpath(*path.parts)
                out.parent.mkdir(parents=True, exist_ok=True)
                if out.exists():
                    check(out.read_bytes(), declared[name], name)
                else:
                    with out.open("xb") as stream:
                        stream.write(data)
            count += 1
    print(f"Verified {count} original UTF-8 files.")


if __name__ == "__main__":
    main()
