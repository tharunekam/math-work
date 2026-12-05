import hashlib
import json
import sys
from pathlib import Path

receipts = Path(sys.argv[1])
files = {
    "three.json": "three-exceptions/receipt.json",
    "graph-criterion.json": "blank-cycle-cover/orientation-receipt.json",
    "cubic.json": "remaining-defects/cubic14.json",
    "shapes.json": "remaining-defects/scalar-receipt.json",
    "cycle-cover.json": "blank-cycle-cover/cover-results.json",
    "six.json": "regular-case/full-orientation/receipt.json",
}
for name, target in files.items():
    data = (receipts / name).read_bytes()
    if json.loads(data) != json.loads(Path(target).read_bytes()):
        raise SystemExit(f"mismatch: {name}")
    print(hashlib.sha256(data).hexdigest(), name)
(receipts / "exit-status.txt").write_text("0\n")
