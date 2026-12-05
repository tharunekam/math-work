"""Authenticate the public receipt chain and bind receipts to this audit's candidates."""
import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from fresh import fetch


def main(output):
    directory = Path(__file__).resolve().parent
    rows = json.loads((directory / "scope.json").read_bytes())["records"]
    expected = {row["path"]: row for row in rows}
    sequence = 0
    digest = "0" * 64
    receipts = []
    while True:
        page = fetch("https://lefttosolve.com/api/receipts?" + urlencode(
            {"after": sequence, "limit": 1000}))
        for entry in page["receipts"]:
            fields = entry["line"].split(" ")
            if entry["seq"] != sequence + 1 or int(fields[1]) != entry["seq"] or fields[-1] != digest:
                raise ValueError("invalid receipt ordering or previous digest")
            digest = hashlib.sha256(entry["line"].encode()).hexdigest()
            if digest != entry["entryHash"]:
                raise ValueError("invalid public receipt digest")
            sequence = entry["seq"]
            received, handle, path, blob, sha256, submission = fields[2:8]
            if path in expected:
                source = expected[path]
                has_fingerprints = bool(source.get("blob") and source.get("sha256"))
                receipts.append({"sequence": sequence, "received": received,
                                 "handle": handle, "path": path, "blob": blob,
                                 "sha256": sha256, "submission": submission,
                                 "source_matches": (blob == source["blob"] and
                                                    sha256 == source["sha256"])
                                                   if has_fingerprints else None})
        if sequence == page["head"]["seq"]:
            if digest != page["head"]["hash"]:
                raise ValueError("public ledger head does not match verified chain")
            break
        if not page["receipts"]:
            raise ValueError("ledger page unavailable")
    data = {"through": sequence, "head_sha256": digest, "intake_paths": len(expected),
            "verified_at": datetime.now(timezone.utc).isoformat(), "receipts": receipts}
    Path(output).write_text(json.dumps(data, indent=2) + "\n")
    for row in receipts:
        if row["received"] >= "2026-12-05T12:00:00Z":
            print(row["sequence"], row["handle"], row["source_matches"], row["path"])
    print("Verified receipt chain through", sequence, digest, "with", len(receipts),
          "intake path matches.")


if __name__ == "__main__":
    main(sys.argv[1])
