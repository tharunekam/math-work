#!/usr/bin/env python3
"""Preserve actual textual run evidence as a lossless deterministic archive and log export."""
import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root, output = args.bundle.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    selected, excluded = [], []
    suffixes = {".json", ".lean", ".py", ".yml", ".yaml", ".md", ".txt", ".tsv", ".stdout", ".stderr"}
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode="w") as archive:
        for path in sorted(root.rglob("*")):
            if not path.is_file():
                continue
            relative = path.relative_to(root).as_posix()
            if path.suffix not in suffixes:
                excluded.append({"path": relative, "bytes": path.stat().st_size,
                                 "retained_in_full_artifact": True})
                continue
            data = path.read_bytes()
            data.decode("utf-8")
            info = tarfile.TarInfo(relative)
            info.size = len(data)
            info.mode = 0o644
            archive.addfile(info, io.BytesIO(data))
            selected.append(dict(path=relative, **identity(data)))
    packed = gzip.compress(stream.getvalue(), compresslevel=9, mtime=0)
    (output / "text-evidence.tar.gz").write_bytes(packed)
    manifest = {"schema": "e107-root-actual-text-export-v1", "archive": identity(packed),
                "members": selected, "excluded_binary_members": excluded,
                "proof_acceptance": False, "source": "ACTUAL_EXECUTED_BUNDLE_BYTES"}
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    encoded = base64.b64encode(packed).decode("ascii")
    print("E107_ROOT_TEXT_EXPORT_BEGIN " + json.dumps(dict(identity(packed), members=len(selected)), sort_keys=True))
    for offset in range(0, len(encoded), 32000):
        print("E107_ROOT_TEXT_EXPORT_CHUNK " + str(offset // 32000) + " " + encoded[offset:offset + 32000])
    print("E107_ROOT_TEXT_EXPORT_END")


if __name__ == "__main__":
    main()
