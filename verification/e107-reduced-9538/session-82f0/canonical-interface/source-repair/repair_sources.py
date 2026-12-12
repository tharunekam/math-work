"""Reproduce the three-byte E107 prototype module-documentation repair.

Only the three owned source files and this directory's receipts are written.
The immutable original proof bytes, attribution, and registered types are kept.
This is a source identity check, not a Lean acceptance receipt.
"""
import argparse
from datetime import datetime, timezone
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

SESSION = "sess-20261211-2255-82f0"
BASELINE = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
CLAIM = "f5c687fe1a81643dd9bc89615f54710ca72df406"
ORIGINAL_RUN = 48930296156
ORIGINAL_WORKER = "3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1"
ROWS = [
    ("Root", 330552, "b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b",
     78, "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"),
    ("Child", 98762, "09271e20a35a25b673f43b5654db0f264a9dc360d642fdc267ef21eea5c2a143",
     84, "df8839cc261fc8ced681454aa0091cf6ce95072310b1f382e1fc6ccf32baeec3"),
    ("Leaf", 2862, "4cdca27ecef91eb0f668ad27cd520078255b5d0772e4acec1fe81abd2c5d2111",
     90, "fabd7826e33a8a8d9fc660404917013672e6319e9ad384c729b7b304ed0ab9f0"),
]


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    args = parser.parse_args()
    root = args.repository.resolve()
    subprocess.run(["git", "-C", str(root), "merge-base", "--is-ancestor", CLAIM, "HEAD"], check=True)
    rows, patch = [], []
    for name, count, original_sha, offset, repaired_sha in ROWS:
        old_path = f"lemmas/E107CanonicalN2xr/{name}.lean"
        new_path = f"lemmas/E107Session82f0/Prototype/{name}.lean"
        original = subprocess.check_output(["git", "-C", str(root), "show", BASELINE + ":" + old_path])
        assert len(original) == count and hashlib.sha256(original).hexdigest() == original_sha
        assert (root / old_path).read_bytes() == original
        assert original.index(b"\n/-\n") + 3 == offset
        assert original.count(b"/-!") == 0
        repaired = original[:offset] + b"!" + original[offset:]
        assert repaired[:offset] + repaired[offset + 1:] == original
        assert hashlib.sha256(repaired).hexdigest() == repaired_sha
        assert repaired.count(b"/-!") == 1
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b", repaired)
        destination = root / new_path
        if destination.exists():
            assert destination.read_bytes() == repaired, "Refuse to overwrite a different owned source"
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(repaired)
        patch.extend(difflib.unified_diff(original.decode().splitlines(keepends=True),
                                         repaired.decode().splitlines(keepends=True),
                                         fromfile=old_path, tofile=new_path))
        rows.append({"original_path": old_path, "source_path": new_path,
                     "original": identity(original), "repaired": identity(repaired),
                     "inserted_bytes": "!", "zero_based_insertion_offset": offset,
                     "inverse_recovers_every_original_byte": True})
    here = Path(__file__).resolve().parent
    patch_bytes = "".join(patch).encode()
    (here / "source.patch").write_bytes(patch_bytes)
    report = {"schema": "e107-prototype-three-byte-docs-repair-v1", "session": SESSION,
              "created_utc": datetime.now(timezone.utc).isoformat(),
              "claim_commit": CLAIM, "original_source_commit": BASELINE,
              "original_run": ORIGINAL_RUN, "original_worker": ORIGINAL_WORKER,
              "source_rows": rows, "total_inserted_bytes": 3,
              "original_proof_type_data_and_credit_bytes_preserved": True,
              "source_patch": identity(patch_bytes),
              "reproducer": identity(Path(__file__).read_bytes()),
              "source_check_command": "python3 verification/e107-reduced-9538/session-82f0/canonical-interface/source-repair/repair_sources.py --repository .",
              "static_forbidden_token_scan": {"sorry": 0, "admit": 0, "axiom": 0, "native_decide": 0},
              "lean_acceptance": False, "all_990_canonical_leaves_proved": False,
              "root_problem_proved": False, "publication_performed": False,
              "scope": "Only the conditional root, singleton21/rest child, and sample21 leaf prototype; strict gate is still required."}
    (here / "repair.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"session": SESSION, "claim": CLAIM, "source_rows": rows,
                      "repair_manifest": identity((here / "repair.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
