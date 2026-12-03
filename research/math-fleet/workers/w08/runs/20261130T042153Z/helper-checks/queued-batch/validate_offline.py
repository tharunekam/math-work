"""Invoke only the deployed adapter's pure request/input/assembly validators.

No adapter phase, Git subprocess, runtime bootstrap, compiler, event dispatch,
or axiom parser with fabricated logs is invoked.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
ADAPTER_PIN = "07f9d72997d451b8e1d0f7c9b3d721968a642eca"
ADAPTER_SHA = "e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    adapter_path = ROOT / "deployed_verify.py"
    assert sha(adapter_path.read_bytes()) == ADAPTER_SHA
    spec = importlib.util.spec_from_file_location("reviewed_deployed_adapter", adapter_path)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    raw_request = (ROOT / "combined-request.json").read_bytes()
    data = adapter.validate_request(raw_request)
    metadata = json.loads((ROOT / "REMOTE_INPUT_METADATA.json").read_text())
    details = []
    total_bytes = 0
    for item in data["helpers"]:
        local = ROOT / item["id"].removeprefix("erdos396-")
        label = "GOVERNOR" if "governor" in item["id"] else "COMPACT"
        inputs = {}
        for role, limit in [("source", adapter.MAX_SOURCE_BYTES),
                            ("guard", adapter.MAX_GUARD_BYTES)]:
            ref = item[role]
            content = (local / (role + ".lean")).read_bytes()
            remote = (ROOT / ("REMOTE_" + label + "_" + role.upper() + ".lean")).read_bytes()
            assert content == remote
            directory_path, filename = ref["path"].rsplit("/", 1)
            matches = [d for d in metadata["directories"]
                       if d["source_commit"] == ref["commit"] and d["path"] == directory_path]
            assert len(matches) == 1
            entries = [e for e in matches[0]["entries"] if e["path"] == filename]
            assert len(entries) == 1
            entry = entries[0]
            assert entry["type"] == "blob" and entry["size"] == len(content)
            assert (local / (role + ".lean")).is_file()
            assert not (local / (role + ".lean")).is_symlink()
            assert os.stat(local / (role + ".lean")).st_mode & 0o111 == 0
            adapter.verify_blob(ref, content, entry["mode"], entry["sha"], limit)
            adapter.check_source_policy(content, role)
            inputs[role] = {**ref, "bytes": len(content), "mode": entry["mode"],
                            "remote_tree": matches[0]["tree"],
                            "immutable_remote_bytes_equal_reviewed_local": True}
            total_bytes += len(content)
        source, guard = ((local / (role + ".lean")).read_bytes()
                         for role in ("source", "guard"))
        assembled, audit = adapter.assembled_bytes(item, source, guard)
        (local / "assembled.lean").write_bytes(assembled)
        (local / "audit.lean").write_bytes(audit)
        expected_names = [d[k] for d in item["declarations"] for k in ("name", "guard_name")]
        assert audit.decode().splitlines() == ["#print axioms _root_." + n for n in expected_names]
        one = {**data, "helpers": [item]}
        details.append({"id": item["id"], "inputs": inputs,
                        "source_declarations_selected": len(item["declarations"]),
                        "expected_actual_axiom_reports": len(expected_names),
                        "declarations": item["declarations"],
                        "assembled_sha256": sha(assembled), "assembled_bytes": len(assembled),
                        "audit_sha256": sha(audit),
                        "individual_verification_key": adapter.verification_key(one)})
    assert total_bytes <= adapter.MAX_BATCH_BYTES
    assert sum(d["source_declarations_selected"] for d in details) == 9
    assert sum(d["expected_actual_axiom_reports"] for d in details) == 18
    prefix = (ROOT / "governor-transfer/source.lean").read_bytes()[:5514]
    assert sha(prefix) == "19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b"
    assert not any(d["name"].startswith("Research.Erdos396.BoundaryCarry.")
                   for item in data["helpers"] for d in item["declarations"])
    reviews = {}
    for filename in ["GOVERNOR_TRANSFER_REVIEW.json", "COMPACT_COUNTEREXAMPLE_SOURCE_REVIEW.json",
                     "COMPACT_EXAMPLE_REVIEW.json", "BOUNDARY_SOURCE.json", "BOUNDARY_VERIFICATION.json",
                     "BOUNDARY_INDEPENDENT_REVIEW.json"]:
        b = (ROOT / filename).read_bytes()
        reviews[filename] = {"sha256": sha(b), "bytes": len(b)}
    gov_review = json.loads((ROOT / "GOVERNOR_TRANSFER_REVIEW.json").read_text())
    compact_review = json.loads((ROOT / "COMPACT_COUNTEREXAMPLE_SOURCE_REVIEW.json").read_text())
    assert gov_review["input_pins"]["GovernorTransfer.lean"]["sha256"] == data["helpers"][0]["source"]["sha256"]
    assert gov_review["input_pins"]["GovernorTransfer.guard.lean"]["sha256"] == data["helpers"][0]["guard"]["sha256"]
    assert compact_review["pins"]["CompactCounterexample.lean"]["sha256"] == data["helpers"][1]["source"]["sha256"]
    assert compact_review["pins"]["CompactCounterexample.guard.lean"]["sha256"] == data["helpers"][1]["guard"]["sha256"]
    active = json.loads((ROOT / "DEPLOYED_REQUEST_SNAPSHOT.json").read_text())
    active_pairs = {(h["source"]["sha256"], h["guard"]["sha256"]) for h in active["helpers"]}
    assert all((h["source"]["sha256"], h["guard"]["sha256"]) not in active_pairs
               for h in data["helpers"])
    result = {
        "schema_version": 1, "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "reviewer": "/root/github_status", "status": "offline_request_and_input_validation_passed",
        "adapter_commit": ADAPTER_PIN, "adapter_sha256": ADAPTER_SHA,
        "adapter_readme_sha256": sha((ROOT / "DEPLOYED_README.md").read_bytes()),
        "pure_adapter_functions_called": ["validate_request", "verify_blob", "check_source_policy",
                                          "assembled_bytes", "verification_key"],
        "request_sha256": sha(raw_request), "request_bytes": len(raw_request),
        "verification_key": adapter.verification_key(data), "runtime_pins": adapter.PINS,
        "helper_count": len(details), "source_declarations_selected": 9,
        "named_guards_selected": 9, "actual_axiom_reports_required": 18,
        "input_bytes_total": total_bytes, "helpers": details, "review_provenance": reviews,
        "reused_prefix_declarations": 7, "reused_prefix_counted_as_new": False,
        "new_source_declarations_actually_kernel_checked": 0,
        "deduplication": {"w10_snapshot_commit": ADAPTER_PIN,
                          "w10_request_id": active["request_id"],
                          "identical_pair_in_active_snapshot": False,
                          "previous_governor_only_proposal": "8d4694137dee19edf3459d7d58f61c223a0efcaf",
                          "queue_rule": "Consume this combined proposal instead of the still-unconsumed governor-only proposal. Refresh individual identities before execution; if GovernorTransfer has already run, reuse its evidence and request only the remaining compact helper.",
                          "progression_obstruction_included": False},
        "compiler_invoked": False, "compiler_exit_code": None, "actual_axiom_reports": None,
        "workflow_event_validated": False, "workflow_dispatched": False,
        "remote_mutations": False, "official_checked": False, "catalog_acceptance": False,
        "limits": "This validates immutable inputs and exact assembly only. It does not supply a Lean, axiom, workflow-event, or catalog verdict."
    }
    target = ROOT / "OFFLINE_VALIDATION.json"
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["status", "request_sha256", "verification_key", "helper_count",
                                           "source_declarations_selected", "actual_axiom_reports_required",
                                           "input_bytes_total", "compiler_invoked"]}, indent=2))
    print("Evidence SHA256:", sha(target.read_bytes()))


if __name__ == "__main__":
    main()
