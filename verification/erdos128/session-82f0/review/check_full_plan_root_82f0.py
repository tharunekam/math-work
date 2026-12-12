#!/usr/bin/env python3
"""Independent full plan/source coverage review; no proof execution or Git edits."""
from __future__ import annotations
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
PREFIX = Path("verification/erdos128/session-82f0")
PLAN = PREFIX / "shards/full/plans/full-d1.json"
BASE = "8760d5b203650dc2c82b91daa45cc6aacd47cc30"
SOURCE = "7098ae7a2503e3ad94f5013b83c111c1f370e481"
TREE = "8b502ce5223ee1b289d637bf495dc88589c251d4"
CELL = "E128Session82f0.FullExplicit.Baseline.Cell"


def hashes(b):
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}


def bound(b, expected):
    actual = hashes(b)
    for k in actual:
        if k in expected:
            assert actual[k] == expected[k], (k, actual, expected)
    return actual


def local(entry):
    p = ROOT / entry["path"]
    assert p.resolve().is_relative_to(ROOT) and not p.is_symlink()
    b = p.read_bytes()
    bound(b, entry)
    return b


def git_bytes(revision, path):
    return subprocess.check_output(["git", "show", revision + ":" + path], cwd=ROOT)


def git_batch(revision, paths):
    process = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    data, _ = process.communicate("".join(revision + ":" + p + "\n" for p in paths).encode())
    assert process.returncode == 0
    offset = 0
    result = {}
    for path in paths:
        end = data.index(b"\n", offset)
        oid, kind, length = data[offset:end].decode().split()
        assert kind == "blob"
        offset = end + 1
        size = int(length)
        b = data[offset:offset + size]
        assert len(b) == size and hashes(b)["git_blob"] == oid
        offset += size
        assert data[offset:offset + 1] == b"\n"
        offset += 1
        result[path] = b
    assert offset == len(data)
    return result


def main():
    plan_raw = (ROOT / PLAN).read_bytes()
    plan = json.loads(plan_raw)
    assert plan["source_commit"] == SOURCE and plan["source_tree"] == TREE
    assert plan["source_base_commit"] == BASE
    actual_tree = subprocess.check_output(["git", "rev-parse", SOURCE + "^{tree}"], cwd=ROOT).decode().strip()
    assert actual_tree == TREE
    assert plan["whole_domain_binding"] is True and plan["registered_stock_verdict"] is None
    assert plan["status"] == "unverified" and plan["alpha"] == "2/5"
    assert plan["baseline_packet_sha256"] == "41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943"
    bound((ROOT / PREFIX / "harness/pins.json").read_bytes(), plan["pins"])
    for entry in plan["source_materialization"].values():
        local(entry)
    local(plan["independent_contract_review"])
    local(plan["request_generator"])
    decoded = {}
    for kind in ("source_manifest", "workload"):
        entry = plan[kind]["gzip"]
        b = git_bytes(BASE, entry["path"])
        bound(b, entry)
        raw = gzip.decompress(b)
        bound(raw, plan[kind]["decoded"])
        decoded[kind] = json.loads(raw)
    manifest = decoded["source_manifest"]
    workload = decoded["workload"]
    assert [s["id"] for s in plan["shards"]] == [f"s{i:02d}" for i in range(16)]
    assert plan["expected_cell_ids"] == [f"baseline:{i}" for i in range(1694)]
    common = plan["common_modules"]
    sample = json.loads((ROOT / PREFIX / "shards/requests/sibling-left.json").read_bytes())
    sample_common = [m for m in sample["modules"] if not m["module"].startswith(CELL)]
    assert len(common) == 13 and common == [m["module"] for m in sample_common]
    entries = {}
    requests = []
    assignments = []
    audit_count = 0
    for shard, assignment in zip(plan["shards"], workload["proposal_16_balanced_shards"]):
        ids = assignment["leaf_ids"]
        assert shard["id"] == f"s{assignment['shard']:02d}"
        assert shard["cell_ids"] == [f"baseline:{i}" for i in ids]
        assert ids == sorted(ids) and len(ids) in (105, 106)
        assignments += ids
        expected_names = common + [CELL + f"{i:04d}" for i in ids]
        assert shard["exports"] == expected_names
        rraw = local(shard["request"])
        request = json.loads(rraw)
        assert request["source_commit"] == SOURCE and request["source_tree"] == TREE
        assert request["source_base_commit"] == BASE
        assert request["pins"] == plan["pins"]
        assert request["cell_ids"] == shard["cell_ids"] and request["shard_id"] == shard["id"]
        assert request["whole_domain_binding"] is False and request["registered_stock_verdict"] is None
        assert request["compile_timeout_seconds"] == request["kernel_timeout_seconds"] == 1800
        assert [m["module"] for m in request["modules"]] == expected_names
        assert request["modules"][:13] == sample_common
        guard = request["contract"]["content"].encode()
        bound(guard, request["contract"])
        assert guard == (ROOT / PREFIX / "shards/full/contracts" / (shard["id"] + ".expected.lean")).read_bytes()
        imports = re.findall(rb"(?m)^import ([A-Za-z0-9_.]+)$", guard)
        assert [x.decode() for x in imports] == expected_names[13:] + ["E128Session82f0.FullExplicit.Assemble"]
        names = request["theorems"]
        assert len(names) == len(set(names)) and "E128Expected82f0.exact_type" not in names
        for i in ids:
            for suffix in ("checked", "sound"):
                assert CELL + f"{i:04d}." + suffix in names
            assert f"E128Expected82f0.cell{i:04d}_exact_type" in names
            assert guard.count(f"theorem cell{i:04d}_exact_type".encode()) == 1
        for entry in request["modules"] + request["data"]:
            prior = entries.setdefault(entry["path"], entry)
            assert prior == entry
        audit_count += len(names) + 1
        requests.append({"id": shard["id"], "leaf_count": len(ids),
                         "request": {"path": shard["request"]["path"], **hashes(rraw)},
                         "named_axiom_targets_including_appended_guard": len(names) + 1})
    assert sorted(assignments) == list(range(1694))
    exported = sorted(set(common + [CELL + f"{i:04d}" for i in range(1694)]))
    assert plan["assembly"]["imported_modules"] == exported and len(exported) == 1707
    final_raw = local(plan["assembly"]["request"])
    final = json.loads(final_raw)
    expected_new = ["E128Session82f0.FullTransfer"]
    expected_new += [f"E128Session82f0.FullExplicit.Baseline.Branches.Group{i:03d}" for i in range(55)]
    expected_new += ["E128Session82f0.FullExplicit.Baseline.Assembly", "E128Session82f0.FullExplicit.Baseline.Result"]
    assert plan["assembly"]["new_modules"] == [m["module"] for m in final["modules"]] == expected_new
    assert len(expected_new) == 58 and not set(expected_new) & set(exported)
    assert final["source_commit"] == SOURCE and final["source_tree"] == TREE
    assert final["source_base_commit"] == BASE and final["pins"] == plan["pins"]
    assert final["whole_domain_binding"] is True and final["registered_stock_verdict"] is None
    assert final["compile_timeout_seconds"] == final["kernel_timeout_seconds"] == 1800
    guard = final["contract"]["content"].encode()
    bound(guard, final["contract"])
    assert guard == (ROOT / PREFIX / "shards/full/contracts/final.expected.lean").read_bytes()
    expected_final_audits = [
        "E128Session82f0.FullExplicit.Baseline.Assembly.core",
        "E128Session82f0.FullExplicit.Baseline.Assembly.donor",
        "E128Session82f0.FullExplicit.Baseline.Result.alternateHeavyRow",
        "E128Expected82f0.original_sparse_type",
        "E128Expected82f0.four_rows_exact_type"]
    assert final["theorems"] == expected_final_audits
    for entry in final["modules"] + final["data"]:
        prior = entries.setdefault(entry["path"], entry)
        assert prior == entry
    raw_by_path = git_batch(SOURCE, sorted(entries))
    for path, entry in entries.items():
        bound(raw_by_path[path], entry)
    source_entries = {p: e for p, e in entries.items() if "module" in e}
    assert len(source_entries) == 1765
    for archived in manifest["files"]:
        p = archived["path"]
        assert p in source_entries
        bound(raw_by_path[p], archived)
        assert hashes(raw_by_path[p])["git_blob"] == archived["git_blob_sha1"]
        assert source_entries[p]["module"] == archived["module"]
    assert len(manifest["files"]) == 1750
    report = {"kind": "INDEPENDENT_FULL_PLAN_SOURCE_COVERAGE_REVIEW_NOT_LEAN_ACCEPTANCE",
              "session_id": "sess-20261211-2255-82f0", "result": "PASS",
              "reproducer_sha256": hashes(Path(__file__).read_bytes())["sha256"],
              "plan": {"path": str(PLAN), **hashes(plan_raw)},
              "source_commit": SOURCE, "source_tree": TREE, "source_base_commit": BASE,
              "exact_frozen_workload_coverage": 1694, "duplicates_or_missing_leaves": 0,
              "verified_actual_source_modules": len(source_entries), "verified_source_or_data_blobs": len(entries),
              "verified_archived_source_members": 1750, "shared_foundation_modules": 13,
              "exported_source_object_names": len(exported), "final_new_modules": len(expected_new),
              "shards": requests, "shard_axiom_targets_including_guards": audit_count,
              "final_request": {"path": plan["assembly"]["request"]["path"], **hashes(final_raw)},
              "final_guard": hashes(guard), "final_named_axiom_targets": final["theorems"] + ["E128Expected82f0.exact_type"],
              "compile_and_kernel_timeout_seconds": 1800,
              "independent_contract_semantics": "Reviewed separately in contracts/independent-review.json; literal final donor/four-row guard manually compared against original definitions and source Result interface.",
              "scope": "Complete D1 mask24574 donor and rows2,3,5,6 only; not the registered16-vertex ancestor or full Erdos128.",
              "lean_acceptance": False, "registered_stock_verdict": None}
    out = ROOT / PREFIX / "review/compact-checker/full-plan-root-review.json"
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"output": str(out.relative_to(ROOT)), **hashes(out.read_bytes()),
                      "sources": len(source_entries), "full_leaf_coverage": 1694,
                      "shard_axiom_targets_including_guards": audit_count}, indent=2))


if __name__ == "__main__":
    main()
