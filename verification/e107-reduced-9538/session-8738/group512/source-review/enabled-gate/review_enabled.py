#!/usr/bin/env python3
"""Verify only the reviewed Group512 enablement delta; no gate or Lean execution."""
from pathlib import Path
import copy
import datetime
import difflib
import hashlib
import json

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
GATE = GROUP / "gate"
INITIAL = GROUP / "source-review/gate-builder"
PREFIX = "verification/e107-reduced-9538/session-8738/group512/gate/"
CHANGED = {"request.json", "adaptation-review.json", "adaptation.patch", "import-closure-tests.json", "staging-manifest.json"}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def main():
    review_raw = (INITIAL / "review.json").read_bytes()
    assert fp(review_raw)["sha256"] == "47d62835c7bfa3fba2c14656b17b59b7a75145dd42022a6ede6e4fdb44b2b14d"
    review = json.loads(review_raw)
    before_request_raw = (INITIAL / "reviewed-disabled-request.json").read_bytes()
    before_manifest_raw = (INITIAL / "reviewed-disabled-staging-manifest.json").read_bytes()
    assert fp(before_request_raw) == review["pinned_files"]["request.json"]
    assert fp(before_manifest_raw) == review["pinned_files"]["staging-manifest.json"]
    before_manifest = json.loads(before_manifest_raw)
    current_manifest_raw = (GATE / "staging-manifest.json").read_bytes()
    assert fp(current_manifest_raw)["sha256"] == "7e60df04ef88d7a59f6ceeed4978af7e786fc481b0884139f20ef5284a0ae069"
    current_manifest = json.loads(current_manifest_raw)
    before_rows = {r["path"].removeprefix(PREFIX): r for r in before_manifest["files"]}
    current_rows = {r["path"].removeprefix(PREFIX): r for r in current_manifest["files"]}
    assert len(before_rows) == 35 and len(current_rows) == 40
    snapshots = {"pre-enable/" + name for name in CHANGED}
    assert set(current_rows) == set(before_rows) | snapshots
    assert set(p.relative_to(GATE).as_posix() for p in GATE.rglob("*") if p.is_file()) == set(current_rows) | {"staging-manifest.json"}
    for name, row in current_rows.items():
        path = GATE / name
        assert not path.is_symlink() and fp(path.read_bytes()) == pin(row)
    changed_originals = {name for name, row in before_rows.items() if fp((GATE / name).read_bytes()) != pin(row)}
    assert changed_originals == CHANGED - {"staging-manifest.json"}
    snapshots_pins = {}
    for name in CHANGED:
        raw = (GATE / "pre-enable" / name).read_bytes()
        expected = fp(before_manifest_raw) if name == "staging-manifest.json" else pin(before_rows[name])
        assert fp(raw) == expected
        snapshots_pins[name] = fp(raw)
    assert (GATE / "pre-enable/request.json").read_bytes() == before_request_raw
    assert (GATE / "pre-enable/staging-manifest.json").read_bytes() == before_manifest_raw

    request_raw = (GATE / "request.json").read_bytes()
    assert request_raw == before_request_raw.replace(b'"enabled": false', b'"enabled": true', 1)
    assert fp(request_raw) == review["prospective_enabled_request"]
    before_request, request = json.loads(before_request_raw), json.loads(request_raw)
    expected_request = copy.deepcopy(before_request)
    expected_request["enabled"] = True
    assert request == expected_request

    before_tests = json.loads((GATE / "pre-enable/import-closure-tests.json").read_bytes())
    tests = json.loads((GATE / "import-closure-tests.json").read_bytes())
    expected_tests = copy.deepcopy(before_tests)
    expected_tests["request_sha256"] = fp(request_raw)["sha256"]
    assert tests == expected_tests

    before_adaptation = json.loads((GATE / "pre-enable/adaptation-review.json").read_bytes())
    adaptation = json.loads((GATE / "adaptation-review.json").read_bytes())
    expected_adaptation = copy.deepcopy(before_adaptation)
    expected_adaptation["request"].update(fp(request_raw), enabled=True)
    assert adaptation == expected_adaptation

    expected_patch = []
    for name in ("check.py", "request.json", "e107-packet-group256-8738.yml"):
        old = (GATE / "baseline" / name).read_text()
        new_name = name.replace("group256", "group512")
        new = (GATE / new_name).read_text()
        expected_patch.extend(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                              fromfile="baseline/" + name, tofile=new_name))
    assert (GATE / "adaptation.patch").read_text() == "".join(expected_patch)

    expected_manifest = copy.deepcopy(before_manifest)
    expected_manifest["request_enabled"] = True
    expected_manifest["files"] = sorted([
        {"path": PREFIX + name, **fp((GATE / name).read_bytes())} for name in current_rows
    ], key=lambda row: row["path"])
    assert current_manifest == expected_manifest
    assert fp((GATE / "check.py").read_bytes()) == review["pinned_files"]["check.py"]
    assert fp((GATE / "e107-packet-group512-8738.yml").read_bytes()) == review["pinned_files"]["e107-packet-group512-8738.yml"]
    source_manifest = json.loads((GROUP / "source-manifest.json").read_bytes())
    for row in source_manifest["written_sources"] + source_manifest["read_only_prerequisites"]:
        assert fp((REPO / row["path"]).read_bytes()) == pin(row)
    assert not (REPO / ".github/workflows/e107-packet-group512-8738.yml").exists()

    report = {
        "status": "EXACT_REVIEWED_ENABLEMENT_DELTA_PASS_NO_LEAN_OR_CI_EXECUTION",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "prior_exact_gate_review": fp(review_raw), "source_checkpoint": review["source_checkpoint"],
        "review_script": fp(Path(__file__).read_bytes()),
        "disabled_request": fp(before_request_raw), "enabled_request": fp(request_raw),
        "old_staging_manifest": fp(before_manifest_raw), "new_staging_manifest": fp(current_manifest_raw),
        "only_original_files_changed": sorted(CHANGED),
        "all_five_disabled_artifacts_preserved_byte_exactly": snapshots_pins,
        "only_request_semantic_change": {"enabled": {"from": False, "to": True}},
        "metadata_deltas": {"import-closure-tests.json": "Only request SHA256",
                            "adaptation-review.json": "Only request identity and enabled Boolean",
                            "adaptation.patch": "Exact deterministic diff against immutable baseline",
                            "staging-manifest.json": "Enabled Boolean, four changed file identities, and five exact disabled snapshots"},
        "all_40_current_manifest_entries_authenticated": True,
        "driver_workflow_and_all_12_source_files_unchanged": True,
        "gate_main_executed": False, "Lean_executed": False, "CI_executed_by_review": False,
        "live_workflow_present_at_review": False, "group512_proved": False,
        "all_990_proved": False, "publication_performed": False,
        "next_step": "Parent-authorized atomic steward checkpoint and activation; then bind only real run identities and authenticate the original artifact before claiming stock/compiler/kernel acceptance."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **fp(target.read_bytes()),
                      "request": fp(request_raw), "manifest": fp(current_manifest_raw)}))


if __name__ == "__main__":
    main()
