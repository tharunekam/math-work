"""Check exact archived Git blob identities (not a Lean compiler test)."""
from hashlib import sha1, sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
rows = json.loads((HERE / "ARCHIVE_PAYLOAD_INDEX.json").read_text(encoding="utf-8"))
assert len(rows) == 58 and len({row["path"] for row in rows}) == 58
for row in rows:
    path = ROOT / row["path"]
    data = path.read_bytes()
    actual = sha1(("blob %d\0" % len(data)).encode("ascii") + data).hexdigest()
    if len(data) != row["bytes"] or actual != row["git_blob_sha1"]:
        raise SystemExit(f"Archive mismatch: {path}")
review = (HERE / "a070251/ORIGINAL_REVIEW_DRAFT.md").read_bytes()
if len(review) != 32246 or sha256(review).hexdigest() != "040f29b0dd765797e7f3a38044248c30f5d467018764e5aa7678c68cb5ee51d9":
    raise SystemExit("Original review draft mismatch")
print("PASS: all 58 original archive members and original review draft match.")
