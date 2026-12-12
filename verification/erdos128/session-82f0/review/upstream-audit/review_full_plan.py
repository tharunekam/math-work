#!/usr/bin/env python3
"""Independent exact request/contract/source review; no compilation or Git writes."""
from pathlib import Path
import datetime
import gzip
import hashlib
import importlib.util
import json
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[5]
P = ROOT / "verification/erdos128/session-82f0"
F = P / "shards/full"
plan_path = F / "plans/full-d1.json"
plan_raw = plan_path.read_bytes()
assert hashlib.sha256(plan_raw).hexdigest() == "17a470e22c7c1a6b9166f6b745f5349c88bfe678a0bf3d1ebf3d8f1702cf4683"
plan = json.loads(plan_raw)
spec = importlib.util.spec_from_file_location("full_bundle_review", F / "bundles.py")
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
adapter_binding = b.binding(F / "bundles.py")
b.validate_plan(plan)
review = json.loads((F / "contracts/independent-review.json").read_bytes())
contracts = {x["id"]: x for x in review["shards"]}
archive = json.loads(gzip.decompress((P / "review/full-explicit-full-v2-archive-manifest.json.gz").read_bytes()))
archive_entries = {x["module"]: x for x in archive["files"]}
tiny = json.loads((P / "shards/requests/sibling-left.json").read_bytes())
common = tiny["modules"][:-1]
assert len(common) == 13
seen, counts, guard_names, request_bindings = [], [], [], []
data_entries = {}


def source_entry_matches_manifest(entry):
    expected = archive_entries[entry["module"]]
    assert entry["path"] == expected["path"] and entry["bytes"] == expected["bytes"]
    assert entry["sha256"] == expected["sha256"] and entry["git_blob"] == expected["git_blob_sha1"]


def check_native_source(entry, commit):
    raw = subprocess.run(["git", "show", commit + ":" + entry["path"]], cwd=ROOT,
                         check=True, stdout=subprocess.PIPE).stdout
    assert b.byte_binding(raw) == {k: entry[k] for k in ("bytes", "sha256", "git_blob")}


for shard in plan["shards"]:
    request_path = ROOT / shard["request"]["path"]
    request = json.loads(request_path.read_bytes())
    b.require_binding(request_path, shard["request"])
    b.validate_request(plan, shard, request)
    request_bindings.append({"role": shard["id"], **shard["request"]})
    assert request["modules"][:13] == common
    contract = contracts[shard["id"]]
    assert request["contract"]["content"].encode() == (ROOT / contract["path"]).read_bytes()
    assert request["theorems"] == contract["theorems"]
    guard_names.extend(x for x in request["theorems"] if x.startswith("E128Expected82f0.cell"))
    ids = [int(x.split(":")[1]) for x in shard["cell_ids"]]
    assert ids == contract["leaf_ids"]
    seen += ids
    for entry in request["modules"][13:]:
        source_entry_matches_manifest(entry)
    assert len(request["data"]) == 3
    for entry in request["data"]:
        if entry["path"] in data_entries:
            assert entry == data_entries[entry["path"]]
        data_entries[entry["path"]] = entry
    counts.append({"id": shard["id"], "leaves": len(ids), "source_modules": len(request["modules"]),
                   "named_audits_plus_exact": len(request["theorems"]) + 1,
                   "guard_bytes": request["contract"]["bytes"], "request_bytes": request_path.stat().st_size})
assert sorted(seen) == list(range(1694)) and len(set(guard_names)) == 1694

final_path = ROOT / plan["assembly"]["request"]["path"]
final = json.loads(final_path.read_bytes())
b.require_binding(final_path, plan["assembly"]["request"])
b.validate_request(plan, plan["assembly"], final, assembly=True)
request_bindings.append({"role": "final", **plan["assembly"]["request"]})
assert final["contract"]["content"].encode() == (F / "contracts/final.expected.lean").read_bytes()
assert final["theorems"] == review["final"]["theorems"] and len(final["modules"]) == 58
for entry in final["modules"]:
    if entry["module"] in archive_entries:
        source_entry_matches_manifest(entry)
    else:
        check_native_source(entry, plan["source_commit"])
assert final["data"] == list(data_entries.values())
for entry in data_entries.values():
    for commit in (plan["source_commit"], plan["source_base_commit"]):
        check_native_source(entry, commit)
assert adapter_binding == b.binding(F / "bundles.py"), "Concurrent adapter modification during review"

result = {"reviewed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
          "status": "FULL_PLAN_SOURCE_AND_CONTRACT_BINDINGS_APPROVED_PENDING_STABLE_ADAPTER_REVIEW",
          "plan": {"path": str(plan_path.relative_to(ROOT)), **b.byte_binding(plan_raw)},
          "adapter_bundles_reviewed": adapter_binding,
          "review_script": {"path": str(Path(__file__).relative_to(ROOT)), **b.binding(Path(__file__))},
          "all17_requests_adapter_valid": True, "exact_1694_coverage": True,
          "exact_independent_guard_bytes_and_names": True,
          "source_entries_bound_to_native_derived_or_authenticated_archive": True,
          "common13_foundations_match_accepted_tiny_exactly": True,
          "data3_exact_at_both_published_base_and_derived_source": True,
          "imported_modules": len(plan["assembly"]["imported_modules"]),
          "final_source_modules": len(final["modules"]), "final_guard": final["contract"]["sha256"],
          "counts": counts, "requests": request_bindings,
          "lean_compilation_performed": False, "full_donor_proved": False, "registered_stock_verdict": None}
output = P / "review/upstream-audit/full-plan-request-review.json"
output.write_bytes((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
print(json.dumps({"review": {"path": str(output.relative_to(ROOT)), **b.binding(output)},
                  "requests": 17, "exact_leaf_coverage": 1694, "imported_modules": 1707,
                  "final_source_modules": 58, "named_independent_guard_count": len(set(guard_names)),
                  "min_max_shard_modules": [min(x["source_modules"] for x in counts), max(x["source_modules"] for x in counts)]}, indent=2))
