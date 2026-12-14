#!/usr/bin/env python3
"""Authenticate the authorized enabled-request delta without rerunning checks."""
from pathlib import Path
import copy
import datetime
import difflib
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
PREFIX = "verification/e107-reduced-9538/session-8738/group256/gate/rebound/"
INACTIVE = "8325e09bb483e9bf644462ad7073ce18e5b12a9e"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def main():
    paths = git("ls-tree", "-r", "--name-only", INACTIVE, "--", PREFIX).decode().splitlines()
    assert len(paths) == 32
    old = {p[len(PREFIX):]: git("show", INACTIVE + ":" + p) for p in paths}
    new = {p[len(PREFIX):]: (REPO / p).read_bytes() for p in paths}
    changed = [name for name in old if old[name] != new[name]]
    expected_changed = {"request.json", "import-closure-tests.json", "rebind-review.json", "rebind.patch", "staging-manifest.json"}
    assert set(changed) == expected_changed
    disabled, enabled = json.loads(old["request.json"]), json.loads(new["request.json"])
    assert disabled["enabled"] is False and enabled["enabled"] is True
    comparison = copy.deepcopy(enabled)
    comparison["enabled"] = False
    assert comparison == disabled
    assert old["request.json"].count(b'"enabled": false') == 1
    assert old["request.json"].replace(b'"enabled": false', b'"enabled": true', 1) == new["request.json"]
    approved = {"bytes": 75551, "sha256": "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58",
                "git_blob": "dd9f339d12b183f287213706bf4adfd403860576"}
    assert identity(new["request.json"]) == approved
    before_tests, after_tests = json.loads(old["import-closure-tests.json"]), json.loads(new["import-closure-tests.json"])
    assert after_tests == {**before_tests, "request_sha256": approved["sha256"]}
    before_review, after_review = json.loads(old["rebind-review.json"]), json.loads(new["rebind-review.json"])
    assert after_review == {**before_review, "request": approved, "request_enabled": True}
    base = GROUP / "gate"
    patch = []
    for name in ("request.json", "e107-packet-group256-8738.yml"):
        patch.extend(difflib.unified_diff((base / name).read_text().splitlines(True), new[name].decode().splitlines(True),
                                         fromfile="initial/" + name, tofile="rebound/" + name))
    assert "".join(patch).encode() == new["rebind.patch"]
    before_manifest, after_manifest = json.loads(old["staging-manifest.json"]), json.loads(new["staging-manifest.json"])
    expected_manifest = copy.deepcopy(before_manifest)
    expected_manifest["request_enabled"] = True
    for row in expected_manifest["files"]:
        local_name = row["path"].removeprefix(PREFIX)
        assert local_name in new
        row.update(identity(new[local_name]))
    assert after_manifest == expected_manifest
    assert identity(new["staging-manifest.json"])["sha256"] == "b8c99373a82dcc61fa82f41392cb640c5b7aaedd4ada1e370a004b103e5020c0"
    assert after_manifest["live_workflow_included"] is False
    source_bindings = []
    for row in enabled["stages"] + enabled["validation_sources"]:
        raw = (REPO / row["source_path"]).read_bytes()
        expected = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
        assert identity(raw) == expected
        assert raw == git("show", INACTIVE + ":" + row["source_path"])
        source_bindings.append({"id": row["id"], "path": row["source_path"], **expected})
    assert len(source_bindings) == 12
    report = {
        "status": "ENABLED_REQUEST_EXACT_DELTA_REVIEW_PASS",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "inactive_checkpoint": INACTIVE, "packet_files_compared": len(paths),
        "changed_files": [{"path": PREFIX + name, "before": identity(old[name]), "after": identity(new[name])} for name in changed],
        "all_other_packet_files_byte_identical": True,
        "only_effective_request_change": "The sole enabled Boolean is false to true.",
        "enabled_request": approved, "enabled_manifest": identity(new["staging-manifest.json"]),
        "driver": identity(new["check.py"]), "workflow": identity(new["e107-packet-group256-8738.yml"]),
        "four_metadata_updates_exactly_derived_from_request_change": True,
        "twelve_source_files_unchanged_from_inactive_checkpoint": source_bindings,
        "review_script": identity(Path(__file__).read_bytes()),
        "source_or_gate_files_modified_by_reviewer": False,
        "tests_rerun": False, "Lean_or_kernel_executed": False, "CI_executed": False,
        "static_activation_blocker": None,
        "actual_run_recording_and_bound_artifact_authentication_required": True,
        "Group256_acceptance_claimed": False, "root_problem_proved": False, "all_990_proved": False}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes()), "changed_files": changed}, indent=2))


if __name__ == "__main__":
    main()
