"""Check the stated exact gaps and frozen input identities; no search."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
manifest = json.loads((HERE / "MANIFEST.json").read_text())
for path, expected in manifest["inputs"].items():
    assert sha256((HERE / path).read_bytes()).hexdigest() == expected

gaps = {
    "no_leaf3": F(2, 3) - F(33, 64),
    "no_leaf7": F(55, 96) - F(33, 64),
    "leaf31_below_half": F(1, 2) - F(65, 128) * F(61, 64),
    "remaining_tail_above_a8": F(65, 128) * F(191, 192) - F(257, 512),
}
assert all(g > 0 for g in gaps.values())
assert gaps["remaining_tail_above_a8"] == F(79, 24576)
tails = {m: F(4, 3) * F(1, 2 ** (m - 1)) for m in (3, 5, 9)}
assert tails == {3: F(1, 3), 5: F(1, 12), 9: F(1, 192)}
assert 2 * 127 - 1 == 11 * 23
assert F(5, 8) * F(13, 16) == F(65, 128)
assert (2 + 1) + (3 + 1) == 6 + 1
print(json.dumps({
    "scope": "Exact arithmetic and fixed input hashes only; universal theorem is the written argument",
    "input_hashes_verified": len(manifest["inputs"]),
    "gaps": {k: str(v) for k, v in gaps.items()},
    "tails": {str(k): str(v) for k, v in tails.items()},
    "witness_replayed": False,
    "exponents_scanned": 0,
    "native_compilations": 0,
    "remote_writes": 0,
}, indent=2))
