"""Freeze a stopped assigned worker's candidate cache and open signed paths.

Session sess-20261211-2255-82f0. The independent process-exit observation is
preserved when a native solver terminates before writing an application
status. Frozen candidates are not treated as verified until exact replay.
"""
from pathlib import Path
from datetime import datetime, timezone
from fractions import Fraction as F
import argparse
import gzip
import hashlib
import json


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def key(path):
    return tuple((tuple(a), str(F(b))) for a, b in path)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--worker-directory", type=Path, required=True)
    cli.add_argument("--process-receipt", type=Path, required=True)
    cli.add_argument("--output-directory", type=Path, required=True)
    args = cli.parse_args()
    process_raw = args.process_receipt.read_bytes()
    process = json.loads(process_raw)
    assert process["process_finished"] is True and type(process["observed_exit_code"]) is int
    input_raw = (args.worker_directory / "input.json").read_bytes()
    metadata = json.loads(input_raw)
    assert metadata["alpha"] == "2/5" and metadata["mask"] == 24574
    assert metadata["full_domain_proved"] is False
    prefix = metadata["initial_assumptions"]
    table, records, manifest = {}, [], []
    for path in sorted((args.worker_directory / "candidate-nodes").glob("*.json")):
        raw = path.read_bytes()
        d = json.loads(raw)
        assert d["alpha"] == "2/5" and d["path"][:len(prefix)] == prefix
        for normal, threshold in d["path"]:
            assert len(normal) == 13 and all(type(x) is int for x in normal)
            assert str(F(threshold)) == threshold
        k = key(d["path"])
        assert k not in table
        selected = {a: b for a, b in d.items() if a not in ("moment", "adjacency", "target")}
        selected.update(source_record_filename=path.name, source_record_sha256=sha(raw), source_record_bytes=len(raw))
        table[k] = selected
        records.append(selected)
        manifest.append({"filename": path.name, "sha256": sha(raw), "bytes": len(raw)})
    reached, frontier = set(), []

    def walk(k):
        if k not in table:
            p = [[list(a), b] for a, b in k]
            frontier.append(p)
            return ["OPEN", sha(json.dumps(p, separators=(",", ":")).encode())[:16]]
        assert k not in reached
        reached.add(k)
        d = table[k]
        if "tree" in d:
            assert d["tree"][0] in ("r", "q")
            return ["candidate_leaf", d["source_record_filename"]]
        a, b = d["split"]
        assert len(a) == 13 and all(type(x) is int for x in a)
        return ["b", a, b, walk(k + ((tuple(a), str(F(b))),)),
                walk(k + ((tuple(-x for x in a), str(-F(b))),))]

    skeleton = walk(key(prefix))
    assert reached == set(table)
    for i, p in enumerate(frontier):
        for q in frontier[:i]:
            length = min(len(p), len(q))
            assert p[:length] != q[:length]
    scope = {k: metadata[k] for k in ("alpha", "mask", "labels", "heavy", "orientation", "initial_assumptions", "full_domain_proved", "session_id", "cell_id")}
    stamp = datetime.now(timezone.utc).isoformat()
    payload = dict(scope, kind="FROZEN_CONDITIONAL_D1_FRONTIER_CACHE", records=records,
                   skeleton=skeleton, open_signed_paths=frontier, created_at_utc=stamp,
                   lean_acceptance=False, exact_leaf_verification="pending",
                   process_receipt_sha256=sha(process_raw), input_sha256=sha(input_raw))
    decoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    packed = gzip.compress(decoded, mtime=0)
    args.output_directory.mkdir(parents=True, exist_ok=False)
    (args.output_directory / "cache.json.gz").write_bytes(packed)
    leaves = [r for r in records if "tree" in r]
    share = sum((F(1, 2)**(len(r["path"])-len(prefix)) for r in leaves), F(0))
    report = dict(scope, kind="FROZEN_CONDITIONAL_D1_FRONTIER", open_signed_paths=frontier,
                  saved_records=len(records), candidate_leaves=len(leaves), open_cells=len(frontier),
                  created_at_utc=stamp, process_observation=process,
                  process_receipt_sha256=sha(process_raw), input_sha256=sha(input_raw),
                  exact_binary_tree_share=str(share), tree_share_is_not_geometric_volume=True,
                  max_relative_depth=max(r["depth"] for r in records),
                  archive_sha256=sha(packed), archive_bytes=len(packed),
                  decoded_archive_sha256=sha(decoded), decoded_archive_bytes=len(decoded),
                  source_record_manifest=manifest, exact_leaf_verification="pending",
                  lean_acceptance=False, snapshot_script_sha256=sha(Path(__file__).read_bytes()))
    raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    path = args.output_directory / "frontier.json"
    path.write_bytes(raw)
    print(json.dumps({k: report[k] for k in ("saved_records", "candidate_leaves", "open_cells", "exact_binary_tree_share", "archive_sha256", "decoded_archive_sha256", "full_domain_proved")}
                     | {"frontier": str(path), "frontier_sha256": sha(raw)}), flush=True)


if __name__ == "__main__":
    main()
