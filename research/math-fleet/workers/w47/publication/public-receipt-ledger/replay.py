"""Verify the portable OMA receipt chain and index paths without contacting any service."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path


def arguments():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ledger", type=Path, help="complete-canonical-receipts.ndjson.gz")
    cli.add_argument("--summary", type=Path, help="bind the replay to the archived frozen head and gzip digest")
    cli.add_argument("--registry", type=Path, help="ready.json containing path, blob and sha256 for each registered file")
    cli.add_argument("--path", action="append", default=[], help="additional exact repository path; repeatable")
    cli.add_argument("--owner", help="include every receipt from this handle, across all repository paths")
    cli.add_argument("--output", type=Path, help="write the resulting JSON to this file instead of stdout")
    return cli.parse_args()


def fail(message):
    raise ValueError(message)


def replay(ledger, registrations, extra_paths, owner):
    by_path = {path: [] for path in set(registrations) | set(extra_paths)}
    all_owner = []
    previous = "0" * 64
    count = 0
    with gzip.open(ledger, "rt", encoding="utf-8") as entries:
        for raw in entries:
            entry = json.loads(raw)
            seq = entry["seq"]
            line = entry["line"]
            parts = line.split(" ")
            if len(parts) != 10 or parts[:2] != ["r1", str(seq)] or seq != count + 1:
                fail(f"nonconsecutive or malformed receipt at {count + 1}")
            digest = hashlib.sha256(line.encode("utf-8")).hexdigest()
            if parts[9] != previous or entry["entryHash"] != digest:
                fail(f"broken entry or chain hash at {seq}")
            count = seq
            previous = digest
            path, handle = parts[4], parts[3]
            wanted_path = path in by_path
            wanted_owner = bool(owner) and handle.lower() == owner.lower()
            if not (wanted_path or wanted_owner):
                continue
            item = {"seq": seq, "received_at": parts[2], "handle": handle, "path": path, "git_blob": parts[5],
                    "source_sha256": parts[6], "submission": parts[7], "signature_sha256": parts[8],
                    "previous_hash": parts[9], "entry_hash": digest}
            if wanted_owner:
                all_owner.append(item)
            if wanted_path:
                if path in registrations:
                    expected = registrations[path]
                    item = dict(item, exact_registered_source=(parts[5], parts[6]) == (expected["blob"], expected["sha256"]))
                by_path[path].append(item)
    return {"head": {"seq": count, "hash": previous}, "paths": {p: by_path[p] for p in sorted(by_path)}, "owner": owner, "owner_receipts": all_owner}


def main():
    args = arguments()
    registered = {}
    if args.registry:
        rows = json.loads(args.registry.read_bytes())["files"]
        registered = {item["path"]: item for item in rows}
        if len(registered) != len(rows):
            fail("registry contains duplicate paths")
    result = replay(args.ledger, registered, args.path, args.owner)
    if args.summary:
        expected = json.loads(args.summary.read_bytes())
        head = expected["head"]
        if any(result["head"][k] != head[k] for k in ("seq", "hash")):
            fail("replayed final head differs from the frozen official head")
        digest = hashlib.sha256()
        with args.ledger.open("rb") as body:
            for chunk in iter(lambda: body.read(1024*1024), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected["portable_receipt_log_sha256"]:
            fail("portable gzip digest differs from the archived digest")
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
