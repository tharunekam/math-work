"""Freeze the union of stable D2 caches without replacing conflicting records.

Transport only. Mathematical acceptance is exclusively verify_d2_sos.py check.
Useful when a resumed search writes only new nodes into a fresh directory.
"""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path

import verify_d2_sos as v


def freeze_union(directories, destination):
    v.source_snapshots()
    v.owned_output(destination)
    v.require(not destination.exists(), "destination must be a fresh owned directory")
    captured, skipped = {}, []
    for directory in directories:
        for path in sorted(directory.iterdir()):
            if not v.NODE_NAME.fullmatch(path.name):
                continue
            try:
                before = path.stat()
                raw = path.read_bytes()
                data = v.read_json(raw)
                after = path.stat()
                v.require((before.st_size, before.st_mtime_ns) ==
                          (after.st_size, after.st_mtime_ns) and raw == path.read_bytes(),
                          "record changed during capture")
                v.check_binding(data, True)
            except (OSError, ValueError) as exc:
                skipped.append({"name": path.name, "origin": str(path.resolve()), "reason": str(exc)})
                continue
            if path.name in captured:
                v.require(captured[path.name][0] == raw,
                          "conflicting record filename across caches: " + path.name)
                captured[path.name][1].append(str(path.resolve()))
            else:
                captured[path.name] = (raw, [str(path.resolve())])
    destination.mkdir(parents=True)
    entries = []
    for name, (raw, origins) in sorted(captured.items()):
        (destination / name).write_bytes(raw)
        entries.append({"name": name, "bytes": len(raw), "sha256": v.digest(raw),
                        "original_paths": origins})
    manifest = {"schema": "D2_IMMUTABLE_CACHE_SNAPSHOT_V1", "session_id": v.SESSION,
                "binding": v.BINDING, "domain": v.DOMAIN, "sources": v.SOURCE_HASHES,
                "alpha": "2/5", "captured_at_utc": datetime.now(timezone.utc).isoformat(),
                "source_directories": [str(p.resolve()) for p in directories],
                "files": entries, "skipped": skipped, "coverage_claim": False}
    output = destination / "snapshot.json"
    output.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    return {"snapshot": str(output), "sha256": v.digest(output.read_bytes()),
            "files": len(entries), "skipped": len(skipped), "coverage_claim": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nodes", type=Path, required=True, action="append")
    parser.add_argument("--output-directory", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(freeze_union(args.nodes, args.output_directory), sort_keys=True))
