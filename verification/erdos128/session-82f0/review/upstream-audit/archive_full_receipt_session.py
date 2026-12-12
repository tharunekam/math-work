#!/usr/bin/env python3
"""Prepare an exact, explicit Git-ready packet after actual independent authentication.

The original small receipt ZIP preserves every raw evidence member. The large
object ZIP and temporary extracted receipt files are never copied into this
archive. This script neither commits nor deletes any cache.
"""
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--directory", required=True)
parser.add_argument("--repository", required=True)
parser.add_argument("--run", type=int, required=True)
parser.add_argument("--role", required=True)
args = parser.parse_args()
D, R = Path(args.directory).resolve(), Path(args.repository).resolve()
assert args.role == "final" or args.role in [f"s{i:02d}" for i in range(16)]


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def dump(path, value):
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


audit = json.loads((D / "authenticated-receipt.json").read_bytes())
assert audit["run_id"] == args.run
if args.role == "final":
    assert audit["status"] == "AUTHENTICATED_FULL_D1_DONOR_AND_FOUR_ROWS_PASS"
    assert audit["full_donor_asserted"] is True
    authenticator = "authenticate_full_final.py"
else:
    assert audit["status"] == "AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY"
    assert audit["shard_id"] == args.role and audit["full_donor_asserted"] is False
    authenticator = "authenticate_full_shard.py"
assert audit["registered_stock_verdict"] is None
code = Path(__file__).resolve().parent / authenticator
assert binding(code.read_bytes()) == audit["authenticator"]
original = (D / "receipt.zip").read_bytes()
assert len(original) == audit["artifacts"]["receipt"]["bytes"]
assert hashlib.sha256(original).hexdigest() == audit["artifacts"]["receipt"]["sha256"]
target = R / "verification/erdos128/session-82f0/shards/full/receipts" / str(args.run) / args.role
target.mkdir(parents=True, exist_ok=True)
names = ["receipt.zip", "member-index.json.gz", "original-object-manifest.json", "authenticated-receipt.json",
         "timing-and-object-profile.json", "github-jobs.json", "github-artifacts.json", "github-job.log"]
if args.role != "final":
    names += ["original-bundle.json", "activation-binding.json"]
for name in names:
    source = D / name
    assert source.is_file() and not source.is_symlink()
    (target / name).write_bytes(source.read_bytes())
(target / authenticator).write_bytes(code.read_bytes())
scope = ("The original full D1 SparseOn true (ImageRegion3) donor at2/5 and original support rows2/3/5/6. "
         "The registered E128 target is not asserted here." if args.role == "final" else
         "Only this shard's exact assigned conditional leaves. The full donor requires all shards and the separate final assembly.")
readme = f"""# Authenticated E128 full-run receipt: {args.role}

SESSION_ID: `sess-20261211-2255-82f0`

Run: https://github.com/tharunekam/math-work/actions/runs/{args.run}
Activation: `{audit['activation_head']}`
Locally derived source: `{audit['source_commit']}`
Published source base: `{audit['source_base_commit']}`

{scope}

`receipt.zip` is the original GitHub receipt artifact, preserved byte-for-byte.
It contains the original command records, stdout, stderr, source snapshots,
runtime/source-materialization records and original complete output indexes.
`member-index.json.gz` preserves the independent per-member byte count, SHA256,
Git blob hash and original compressed size for both receipt and object ZIPs.
The original object manifest and raw job log are retained separately.

The object ZIP was independently streamed and all exported object bytes were
hashed. No `.olean` was extracted locally. That ZIP is retained as the exact
hosted artifact identified by its original artifact ID/digest in the audit and
GitHub metadata; it is not duplicated in this receipt archive. Per-shard guard
objects are intentionally absent from shard exports: their original hashes,
strict/kernel commands and axiom outputs are authenticated, while their omitted
object bytes are not claimed to have been streamed. Fresh final guard bytes
are included and checked in the final object artifact.

The authenticator source is preserved exactly at the hash reported in the
audit. This packet is proof evidence, not a registered upstream stock verdict.
"""
(target / "README.md").write_bytes(readme.encode())
paths = [target / name for name in names] + [target / authenticator, target / "README.md"]
manifest = {"session_id": "sess-20261211-2255-82f0", "run_id": args.run, "role": args.role, "raw_receipt_zip_preserved_byte_for_byte": True,
            "compiled_object_zip_archived_here": False,
            "files": [{"path": path.name, **binding(path.read_bytes())} for path in paths]}
manifest_path = target / "archive-manifest.json"
dump(manifest_path, manifest)
paths.append(manifest_path)
ready = {"session_id": "sess-20261211-2255-82f0", "purpose": "Preserve authenticated actual full-run receipt bytes; no selector/workflow mutation",
         "run_id": args.run, "role": args.role,
         "files": [{"path": str(path.relative_to(R)), **binding(path.read_bytes())} for path in paths]}
ready_path = D / "archive-ready.json"
dump(ready_path, ready)
print(json.dumps({"ready": str(ready_path), "files": len(paths),
                  "bytes": sum(entry["bytes"] for entry in ready["files"]),
                  "receipt_artifact": audit["artifacts"]["receipt"],
                  "full_donor_asserted": audit["full_donor_asserted"]}, indent=2))
