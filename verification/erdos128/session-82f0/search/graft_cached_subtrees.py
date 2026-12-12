"""Assemble the D1 alpha=2/5 candidate from hash-bound disjoint components.

Session sess-20261211-2255-82f0. Nested frozen caches retain complete global
signed paths. Completed subtrees may fill exactly the missing paths, never
overwrite existing nodes. Both unchanged full-domain Fraction verifiers must
still replay the resulting complete packet before any full-domain verdict.
"""
from pathlib import Path
from fractions import Fraction as F
import argparse
import gzip
import hashlib
import json

OWNED = Path(__file__).resolve().parent.parent
NORMAL = [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]
SCOPE = {"alpha": "2/5", "mask": 24574, "labels": list(range(1, 13)) + [14],
         "heavy": [1, 2, 3, 4, 5, 6, 7, 9], "orientation": []}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def key(path):
    for a, b in path:
        assert len(a) == 13 and all(type(x) is int for x in a)
        assert str(F(b)) == b
    return tuple((tuple(a), str(F(b))) for a, b in path)


def count(tree):
    if tree[0] in ("q", "r"):
        return (1, 0, 0)
    assert tree[0] == "b"
    left, right = count(tree[3]), count(tree[4])
    return (left[0] + right[0], left[1] + right[1] + 1, max(left[2], right[2]) + 1)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--manifest", required=True, type=Path)
    cli.add_argument("--manifest-sha256", required=True)
    cli.add_argument("--output-directory", required=True, type=Path)
    args = cli.parse_args()
    manifest_raw = args.manifest.read_bytes()
    assert sha(manifest_raw) == args.manifest_sha256
    inputs = json.loads(manifest_raw)
    assert inputs["kind"] == "FULL_D1_CANDIDATE_ASSEMBLY_INPUTS"
    assert inputs["root_split"] == [NORMAL, "1/2"]
    for field, expected in SCOPE.items():
        assert inputs[field] == expected
    bindings = []

    def load(ref, compressed=False):
        path = OWNED / ref["path"]
        assert path.resolve().is_relative_to(OWNED.resolve())
        raw = path.read_bytes()
        assert sha(raw) == ref["sha256"], str(path)
        bindings.append({"path": ref["path"], "sha256": sha(raw), "bytes": len(raw)})
        return json.loads(gzip.decompress(raw) if compressed else raw)

    left = load(inputs["left"])
    assert left["alpha"] == "2/5" and left["orientation"] == []
    assert left["assumed_rows"] == [[NORMAL, "1/2"]]
    records = {}
    cache_regions = []
    for entry in inputs["caches"]:
        frontier = load(entry["frontier"])
        frozen = load(entry["archive"], compressed=True)
        for field, expected in SCOPE.items():
            assert frontier[field] == frozen[field] == expected
        assert frontier["archive_sha256"] == entry["archive"]["sha256"]
        assert frozen["open_signed_paths"] == frontier["open_signed_paths"]
        assert frozen["initial_assumptions"] == frontier["initial_assumptions"]
        prefix = key(frozen["initial_assumptions"])
        assert prefix not in records, "A nested cache must start at a previously open region"
        cache_regions.append(prefix)
        assert len(frozen["records"]) == frontier["saved_records"]
        for record in frozen["records"]:
            k = key(record["path"])
            assert k[:len(prefix)] == prefix and k not in records
            assert record["alpha"] == "2/5"
            records[k] = record
    completions = {}
    reviewed = []
    for entry in inputs["completions"]:
        request = load(entry["request"])
        packet = load(entry["packet"])
        review = load(entry["review"])
        assert packet["request_sha256"] == entry["request"]["sha256"]
        for field, expected in SCOPE.items():
            assert packet[field] == request[field] == expected
        assert packet["initial_assumptions"] == request["initial_assumptions"]
        assert packet["full_domain_proved"] is False and packet["lean_acceptance"] is False
        assert review["status"] == "both_conditional_fraction_checks_passed"
        assert review["packet_sha256"] == entry["packet"]["sha256"]
        assert review["request_sha256"] == entry["request"]["sha256"]
        assert review["initial_assumptions"] == packet["initial_assumptions"]
        k = key(packet["initial_assumptions"])
        assert k not in completions and k not in records
        completions[k] = packet["subtree"]
        reviewed.append({"cell_id": request["cell_id"], "review_sha256": entry["review"]["sha256"],
                         "packet_sha256": entry["packet"]["sha256"], "leaves": review["totals"]["leaves"]})
    seen_records, seen_completions = set(), set()

    def graft(k):
        if k in completions:
            assert k not in seen_completions
            seen_completions.add(k)
            return completions[k]
        assert k in records and k not in seen_records, "Missing or repeated region: full cover is required"
        seen_records.add(k)
        record = records[k]
        if "tree" in record:
            assert record["tree"][0] in ("r", "q")
            return record["tree"]
        a, b = record["split"]
        assert len(a) == 13 and all(type(x) is int for x in a)
        b = F(b)
        positive = k + ((tuple(a), str(b)),)
        negative = k + ((tuple(-x for x in a), str(-b)),)
        return ["b", a, str(b), graft(positive), graft(negative)]

    right_prefix = [[[-x for x in NORMAL], "-1/2"]]
    right_tree = graft(key(right_prefix))
    assert seen_records == set(records) and seen_completions == set(completions)
    assert all(k in seen_records for k in cache_regions)
    right = dict(SCOPE, kind="CONDITIONAL_SPARSE_HALF_SUBTREE", assumed_rows=right_prefix,
                 subtree=right_tree, full_domain_proved=False,
                 independent_validation="component_reviews_available_full_graft_pending")
    whole = {"alpha": "2/5", "orientation": [], "tree": ["b", NORMAL, "1/2", left["subtree"], right_tree]}
    args.output_directory.mkdir(parents=True, exist_ok=True)
    outputs = []
    for name, packet in (("conditional-right-assembled.json", right), ("full-2-5-uncompressed-right.json", whole)):
        raw = json.dumps(packet, separators=(",", ":")).encode()
        (args.output_directory / name).write_bytes(raw)
        outputs.append({"filename": name, "bytes": len(raw), "sha256": sha(raw)})
    total = count(whole["tree"])
    report = dict(SCOPE, kind="FULL_DOMAIN_CANDIDATE_ASSEMBLY_ONLY", full_domain_proved=False,
                  lean_acceptance=False, status="requires_both_unchanged_full_domain_verifiers",
                  input_manifest_sha256=args.manifest_sha256, source_bindings=bindings,
                  completed_frontier_receipts=reviewed, root_split=[NORMAL, "1/2"],
                  left_leaves=count(left["subtree"])[0], right_leaves=count(right_tree)[0],
                  leaves=total[0], splits=total[1], max_depth=total[2], outputs=outputs,
                  assembler_sha256=sha(Path(__file__).read_bytes()))
    (args.output_directory / "assembly.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "left_leaves", "right_leaves", "leaves", "splits", "max_depth", "outputs", "full_domain_proved", "lean_acceptance")}), flush=True)


if __name__ == "__main__":
    main()
