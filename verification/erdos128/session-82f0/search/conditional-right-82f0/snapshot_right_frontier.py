"""Freeze the stopped RIGHT cache and its exact OPEN signed frontier.

This authenticates finite branch/certificate data and preserves candidate
leaves. It is not a full theorem or a replacement for the two Fraction checks.
"""
from pathlib import Path
from fractions import Fraction as F
from datetime import datetime, timezone
import gzip
import hashlib
import json
from run_conditional_right import HERE, INITIAL, CONTEXT


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def key(path):
    return tuple((tuple(a), str(F(b))) for a, b in path)


def main():
    status_path = HERE / "run-status.json"
    assert status_path.exists(), "Wait for the bounded worker to stop before freezing"
    status_raw = status_path.read_bytes()
    status = json.loads(status_raw)
    assert status["initial_assumptions"] == INITIAL and status["full_domain_proved"] is False
    records, table, file_manifest = [], {}, []
    for path in sorted((HERE / "right-subtree.conditional-nodes").glob("*.json")):
        raw = path.read_bytes()
        value = json.loads(raw)
        assert value["alpha"] == "2/5" and value["path"][:1] == INITIAL
        assert value["initial_assumptions"] == INITIAL and value["full_domain_proved"] is False
        k = key(value["path"])
        assert k not in table
        selected = {a: b for a, b in value.items() if a not in ("moment", "adjacency", "target")}
        selected.update(source_record_filename=path.name, source_record_sha256=digest(raw),
                        source_record_bytes=len(raw))
        records.append(selected)
        table[k] = selected
        file_manifest.append({"filename": path.name, "bytes": len(raw), "sha256": digest(raw)})
    frontier, reached = [], set()

    def walk(k):
        if k not in table:
            path = [[list(a), b] for a, b in k]
            frontier.append(path)
            return ["OPEN", digest(json.dumps(path, separators=(",", ":")).encode())[:16]]
        assert k not in reached
        reached.add(k)
        record = table[k]
        if "tree" in record:
            assert record["tree"][0] in ("r", "q")
            return ["candidate_leaf", record["source_record_filename"]]
        a, b = record["split"]
        assert len(a) == 13 and all(type(x) is int for x in a)
        return ["b", a, b, walk(k+((tuple(a), str(F(b))),)),
                walk(k+((tuple(-x for x in a), str(-F(b))),))]

    skeleton = walk(key(INITIAL))
    assert reached == set(table), "Unreachable saved record"
    assert len({key(p) for p in frontier}) == len(frontier)
    assert all(not (a != b and a == b[:len(a)]) for a in map(key, frontier) for b in map(key, frontier))
    stamp = datetime.now(timezone.utc).isoformat()
    payload = dict(CONTEXT, kind="FROZEN_CONDITIONAL_D1_RIGHT_CACHE", created_at_utc=stamp,
                   records=records, skeleton=skeleton, open_signed_paths=frontier,
                   exact_leaf_verification="pending_final_dual_check",
                   run_status_sha256=digest(status_raw))
    decoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    compressed = gzip.compress(decoded, mtime=0)
    archive = HERE / "final-right-cache.json.gz"
    archive.write_bytes(compressed)
    leaves = [r for r in records if "tree" in r]
    share = sum((F(1, 2)**(len(r["path"])-1) for r in leaves), F(0))
    report = dict(CONTEXT, kind="FROZEN_CONDITIONAL_D1_RIGHT_FRONTIER", created_at_utc=stamp,
                  stopped_worker_status=status, run_status_sha256=digest(status_raw),
                  input_sha256=digest((HERE / "input.json").read_bytes()),
                  snapshot_script_sha256=digest(Path(__file__).read_bytes()),
                  saved_records=len(records), candidate_leaves=len(leaves),
                  open_signed_paths=frontier, open_cells=len(frontier),
                  max_relative_depth=max(r["depth"] for r in records),
                  exact_binary_tree_share=str(share),
                  tree_share_is_not_geometric_volume=True,
                  archive_path=str(archive), archive_bytes=len(compressed),
                  archive_sha256=digest(compressed), decoded_archive_bytes=len(decoded),
                  decoded_archive_sha256=digest(decoded),
                  exact_leaf_verification="pending_final_dual_check",
                  source_record_manifest=file_manifest)
    raw = (json.dumps(report, sort_keys=True, indent=2)+"\n").encode()
    target = HERE / "final-right-frontier.json"
    target.write_bytes(raw)
    print(json.dumps({k: report[k] for k in ("kind", "saved_records", "candidate_leaves", "open_cells",
                                            "max_relative_depth", "exact_binary_tree_share", "archive_bytes",
                                            "archive_sha256", "decoded_archive_sha256", "full_domain_proved")}
                     | {"frontier_path": str(target), "frontier_sha256": digest(raw)}, sort_keys=True))


if __name__ == "__main__":
    main()
