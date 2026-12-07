"""Recover only the 183 immutable Lean sources for the verified 45-site capacity proof."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

parser = argparse.ArgumentParser()
parser.add_argument("archive", type=Path)
parser.add_argument("receipt", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
expected_archive = "78f9685c06e90293f1f3eecbda3e10ae775300219a1e6cedd95bc90170cdec51"
if args.archive.stat().st_size != 4921986 or sha256(args.archive.read_bytes()).hexdigest() != expected_archive:
    raise ValueError("original 15966876837 archive size or SHA-256 differs")
expected = json.loads(args.receipt.read_bytes())["sources"]
if len(expected) != 183:
    raise ValueError("original source inventory differs")
args.output.mkdir(parents=True, exist_ok=True)
with ZipFile(args.archive) as package:
    failure = package.testzip()
    if failure is not None:
        raise ValueError("ZIP member failed CRC: " + failure)
    for basename, digest in expected.items():
        found = [item for item in package.infolist() if Path(item.filename).name == basename]
        if len(found) != 1:
            raise ValueError("missing or duplicate original member " + basename)
        data = package.read(found[0])
        if sha256(data).hexdigest() != digest:
            raise ValueError("original source digest differs for " + basename)
        (args.output / basename).write_bytes(data)
print(json.dumps({"artifact": 15966876837, "sha256": expected_archive,
                  "source_files": len(expected), "crc": "passed"}))
