"""Reconstruct and verify the exact original GitHub Actions spectrum archive."""

from pathlib import Path
import argparse
import hashlib
import io
import json
import zipfile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
args = parser.parse_args()
directory = Path(__file__).resolve().parent
manifest = json.loads((directory / "manifest.json").read_bytes())
chunks = []
for part in manifest["parts"]:
    data = (directory / part["path"]).read_bytes()
    assert len(data) == part["bytes"], part["path"]
    assert hashlib.sha256(data).hexdigest() == part["sha256"], part["path"]
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == part["git_blob"], part["path"]
    chunks.append(data)
archive = b"".join(chunks)
assert len(archive) == manifest["bytes"]
assert hashlib.sha256(archive).hexdigest() == manifest["sha256"]
with zipfile.ZipFile(io.BytesIO(archive)) as original:
    assert original.testzip() is None
    objects = [name for name in original.namelist() if name.endswith(".olean")]
    assert len(objects) == 93
    assert all(original.getinfo(name).file_size >= 64 for name in objects)
if args.output.exists():
    assert args.output.read_bytes() == archive, "An existing output has different bytes."
else:
    pending = args.output.with_suffix(args.output.suffix + ".pending")
    pending.write_bytes(archive)
    assert pending.read_bytes() == archive
    pending.replace(args.output)
print(json.dumps({"parts": len(chunks), "bytes": len(archive), "sha256": manifest["sha256"],
                  "zip_crc_valid": True, "intact_original_objects": len(objects),
                  "original_run": manifest["run"], "output": str(args.output), "exit_status": 0}), flush=True)
