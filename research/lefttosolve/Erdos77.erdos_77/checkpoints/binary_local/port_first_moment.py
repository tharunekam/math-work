"""Stage the pinned Lean 4.33.0 source for the Lean 4.33.1 warning-as-error gate."""
from hashlib import sha256
import json
from pathlib import Path
import sys

SOURCE_HASH = "1f8a9fc49f7d597c52ecdadfb27a67c4fb822468a71ac851c99b988f33162777"
PORT_HASH = "5d4a796fc13571b18049c8c55d3ceba67f9e67cd007e3a1e055ae63a9dc26fd0"
OLD = "theorem exists_coloring_no_isMonochromatic (n k : ℕ) (hk : 2 ≤ k)".encode()
NEW = "theorem exists_coloring_no_isMonochromatic (n k : ℕ) (_hk : 2 ≤ k)".encode()

source, receipt = map(Path, sys.argv[1:])
original = source.read_bytes()
if sha256(original).hexdigest() != SOURCE_HASH or original.count(OLD) != 1:
    raise SystemExit("unexpected original Ramsey source or theorem declaration")
updated = original.replace(OLD, NEW)
if sha256(updated).hexdigest() != PORT_HASH:
    raise SystemExit("unexpected port digest")
source.write_bytes(updated)
receipt.write_text(json.dumps({
    "repository": "yidiq7/ProbMethodCombinatorics",
    "revision": "12a1781f83ae71745f9bf2ca67afb717125508e5",
    "path": "ProbMethodCombinatorics/Ramsey.lean",
    "original_sha256": SOURCE_HASH,
    "staged_sha256": PORT_HASH,
    "edit": "Rename the unused binder hk to _hk in exists_coloring_no_isMonochromatic.",
}, indent=2) + "\n")
