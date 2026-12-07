"""Replay compressed native19 tree archives against the original 7#1352 coordinate data."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("archives", type=Path, nargs="+")
    args = parser.parse_args()
    verifier = Path(__file__).with_name("verify-complete-native-root.py")
    seen = set()
    records = []
    with tempfile.TemporaryDirectory() as scratch:
        folder = Path(scratch)
        for name in args.archives:
            batch = json.loads(name.read_bytes())
            if batch["condition"] != [7, 1352] or batch["roots"] != [r["id"] for r in batch["verified"]]:
                raise ValueError(f"incorrect archive scope in {name}")
            for entry in batch["verified"]:
                row = entry["id"]
                if row in seen:
                    raise ValueError(f"duplicate original row {row}")
                seen.add(row)
                raw = zlib.decompress(base64.b64decode(entry["proof_zlib_base64"], validate=True))
                if len(raw) != entry["raw_bytes"] or hashlib.sha256(raw).hexdigest() != entry["raw_sha256"]:
                    raise ValueError(f"altered tree bytes for row {row}")
                if json.loads(raw)["excluded"] != [19, row]:
                    raise ValueError(f"incorrect original row for {row}")
                tree = folder / "tree.json"
                output = folder / "checked.json"
                tree.write_bytes(raw)
                subprocess.run([sys.executable, str(verifier), str(args.data), str(tree), str(output)], check=True)
                verified = json.loads(output.read_bytes())
                if verified["independently_checked_nodes"] != entry["coordinate_replay"]["nodes"]:
                    raise ValueError(f"tree size mismatch for {row}")
                records.append(verified)
    args.receipt.write_text(json.dumps({"condition": [7, 1352], "checked": records}, separators=(",", ":")) + "\n")
    print(f"Verified {len(records)} original marked native cases and {sum(r['independently_checked_nodes'] for r in records)} proof nodes.")


if __name__ == "__main__":
    main()
