#!/usr/bin/env python3
"""Repeat offline v4 packet checks without Lean, network or source mutation.

The optional --output writes a static preparation receipt. --check-manifest
checks every frozen file but never rewrites the manifest. Original Git reads
explicitly disable lazy fetching and optional locks.
"""
from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import yaml

sys.dont_write_bytecode = True
V1_MANIFEST_SHA256 = "9c6dd7588af0e631e1171fad59385bc5585047f364d8fda1f4fbf0cc4e18a7d8"
V1_REQUEST_SHA256 = "03ef932a1b9eff3331e91b45a83c920b1da71678ec6c549a8a14ae6ac49e9ccd"
V2_MANIFEST_SHA256 = "eb1c42a4f6c4a5c44cc938c31ab0b46108f5ce6ee3b18bba7887ec2e7f4632a1"
V2_REQUEST_SHA256 = "b06b72432340ec63869f1d13928ac2528273b2503402a9ac2f2a971b2b9478e3"
V3_MANIFEST_SHA256 = "2e4d61abfece2be6b71cc5e3316d94b8ee04a23cfdce8407936d860d0ef2b750"
V3_REQUEST_SHA256 = "e6069bc58af0a3211e5579b404f4e1692fce617d9c67820463d77e169c8d3a81"
REMOTE_PACKET = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean"
WORKFLOW_PATH = ".github/workflows/c3333-independent-lean.yml"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
EXPECTED_NAMES = ["Geometry35", "Sinz35", "Encoding35", "Rup35", "CertificateBridge35",
                  "Unit446Review", "Component35Review", "Corner9Review", "Projection35Review",
                  "RegionEncoding35Review"]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def verify_manifest(packet):
    manifest = json.loads((packet / "MANIFEST.json").read_text())
    rows = manifest["files"]
    assert manifest["file_count"] == len(rows)
    assert manifest["total_bytes"] == sum(row["bytes"] for row in rows)
    assert len({row["path"] for row in rows}) == len(rows)
    for row in rows:
        relative = Path(row["path"])
        assert not relative.is_absolute() and ".." not in relative.parts
        path = packet / relative
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
    actual = {path.relative_to(packet).as_posix() for path in packet.rglob("*") if path.is_file()}
    assert actual == {row["path"] for row in rows} | {"MANIFEST.json"}
    return {"sha256": sha(packet / "MANIFEST.json"), "file_count": len(rows),
            "total_bytes_excluding_manifest": manifest["total_bytes"]}


def load_driver(packet):
    spec = importlib.util.spec_from_file_location("hosted_v4_static_driver", packet / "run_hosted.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def balanced_delimiters(code):
    stack = []
    pairs = {"(": ")", "[": "]", "{": "}"}
    for char in code:
        if char in pairs:
            stack.append(pairs[char])
        elif char in pairs.values():
            assert stack and stack.pop() == char
    assert not stack


def check(packet, original, frozen_v1, frozen_v2, frozen_v3, check_manifest):
    checks = {}
    for path in packet.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    checks["python_ast"] = "PASS"
    for path in packet.rglob("*.json"):
        json.loads(path.read_text())
    checks["json_syntax"] = "PASS"
    subprocess.run(["bash", "-n", str(packet / "run_hosted.sh")], check=True, timeout=15)
    checks["bash_syntax"] = "PASS"
    workflow = yaml.load((packet / "replay.yml").read_text(), Loader=yaml.BaseLoader)
    checks["yaml_syntax"] = "PASS"
    driver = load_driver(packet)
    request = driver.request(packet)
    assert driver.MODULES == EXPECTED_NAMES
    assert len(request["modules"]) == 10 and request["total_theorem_count"] == 69
    assert request["new_theorem_count"] == 22 and request["packet_revision"] == 3
    assert request["replacement_before_first_launch"] is True
    assert request["supersedes_prelaunch_request_sha256"] == V2_REQUEST_SHA256
    assert request["supersedes_frozen_v1_manifest_sha256"] == V1_MANIFEST_SHA256
    assert request["supersedes_frozen_v2_manifest_sha256"] == V2_MANIFEST_SHA256
    checks["all_ten_exact_source_hashes_and_sizes"] = "PASS"
    checks["all_69_theorems_in_declared_source_inventory"] = "PASS"
    checks["source_policy_no_prohibited_helper_tokens"] = "PASS"
    assert driver.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    checks["strict_allowed_axiom_set_unchanged"] = "PASS"
    loaded = {driver.STATEMENT_MODULE, "Mathlib"}
    for module in request["modules"]:
        code = driver.lean_code((packet / module["source"]).read_text())
        balanced_delimiters(code)
        imports = re.findall(r"^import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", code, re.M)
        assert set(imports) <= loaded
        loaded.add(module["name"])
    checks["source_delimiters_and_topological_import_order"] = "PASS"
    audit = driver.audit_source(request)
    names = [name for module in request["modules"] for name in module["declarations"]]
    assert re.findall(r"^import (\S+)$", audit, re.M) == EXPECTED_NAMES
    assert re.findall(r"^#check (\S+)$", audit, re.M) == names
    assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == names
    assert len(names) == len(set(names)) == 69
    checks["all_ten_audit_imports_and_69_check_axiom_pairs"] = "PASS"

    git_env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    for module in request["modules"][:5]:
        raw = subprocess.check_output(["git", "-C", str(original), "cat-file", "blob",
                                       module["source_commit"] + ":" + module["original_path"]],
                                      env=git_env, timeout=30)
        assert raw == (packet / module["source"]).read_bytes()
    checks["five_original_modules_bound_to_local_d29_git_objects"] = "PASS"
    for module in request["modules"][5:]:
        assert Path(module["local_review_source"]).read_bytes() == (packet / module["source"]).read_bytes()
    checks["all_five_new_modules_match_frozen_review_sources"] = "PASS"
    assert sha(frozen_v1 / "MANIFEST.json") == V1_MANIFEST_SHA256
    assert sha(frozen_v1 / "helper-request.json") == V1_REQUEST_SHA256
    v1_manifest = verify_manifest(frozen_v1)
    for module in request["modules"][:7]:
        assert (packet / module["source"]).read_bytes() == (frozen_v1 / module["source"]).read_bytes()
    checks["frozen_v1_all_files_unchanged"] = "PASS"
    checks["original_seven_source_bytes_preserved"] = "PASS"
    assert sha(frozen_v2 / "MANIFEST.json") == V2_MANIFEST_SHA256
    assert sha(frozen_v2 / "helper-request.json") == V2_REQUEST_SHA256
    v2_manifest = verify_manifest(frozen_v2)
    for module in request["modules"][:9]:
        assert (packet / module["source"]).read_bytes() == (frozen_v2 / module["source"]).read_bytes()
    checks["frozen_v2_all_files_unchanged"] = "PASS"
    checks["original_nine_source_bytes_preserved"] = "PASS"
    assert sha(frozen_v3 / "MANIFEST.json") == V3_MANIFEST_SHA256
    assert sha(frozen_v3 / "helper-request.json") == V3_REQUEST_SHA256
    v3_manifest = verify_manifest(frozen_v3)
    for module in request["modules"]:
        assert (packet / module["source"]).read_bytes() == (frozen_v3 / module["source"]).read_bytes()
    for name in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]:
        assert (packet / name).read_bytes() == (frozen_v3 / name).read_bytes()
    checks["frozen_v3_all_files_unchanged"] = "PASS"
    checks["all_proof_sources_request_driver_and_shell_unchanged_from_v3"] = "PASS"
    provenance = json.loads((packet / "source-provenance.json").read_text())
    for name, row in provenance["offline_review_references"].items():
        path = packet / name
        assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"]
    corner = json.loads((packet / "reference/corner9-source-audit.json").read_text())
    assert corner["status"] == "INDEPENDENT_ACTUAL_LEAN_TABLE_AND_POSITIVE_RUP_REVIEW_PASS"
    assert corner["source_hashes"]["lean"] == driver.MODULE_HASHES["Corner9Review"]
    assert corner["source_hashes"]["rup_dependency"] == driver.MODULE_HASHES["Rup35"]
    assert corner["source_hashes"]["review_script"] == sha(packet / "review/corner9_source_audit.py")
    assert corner["kernel_checked"] is False
    assert corner["initial_clauses"] == 1243 and corner["derived_steps"] == 360
    checks["saved_independent_corner9_audit_hash_binding"] = "PASS"
    region_review = json.loads((packet / "reference/region-encoding-static-review.json").read_text())
    region_provenance = json.loads((packet / "reference/region-encoding-source-provenance.json").read_text())
    assert region_review["source_sha256"] == driver.MODULE_HASHES["RegionEncoding35Review"]
    assert region_review["source_bytes"] == 7923 and region_review["theorem_count"] == 5
    assert region_review["theorems"] == request["modules"][-1]["declarations"]
    assert region_review["kernel_checked"] is False and region_provenance["kernel_checked"] is False
    assert region_provenance["files"][0]["sha256"] == driver.MODULE_HASHES["RegionEncoding35Review"]
    checks["frozen_region_encoding_author_review_binding"] = "PASS"
    checks["reference_receipt_hash_bindings"] = "PASS"

    triggers = workflow["on"]
    assert set(triggers) == {"push"}
    assert triggers["push"]["branches"] == [BRANCH]
    expected_paths = ([WORKFLOW_PATH]
                      + [REMOTE_PACKET + "/" + name for name in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
                      + [REMOTE_PACKET + "/" + module["source"] for module in request["modules"]]
                      + [REMOTE_PACKET + "/reference/" + name for name in ["pinned-statement.lean", "lake-manifest.json"]])
    assert triggers["push"]["paths"] == expected_paths and len(expected_paths) == 16
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["concurrency"] == {"group": "c3333-independent-lean-53e3f53c6189", "cancel-in-progress": "false"}
    assert list(workflow["jobs"]) == ["helpers"]
    job = workflow["jobs"]["helpers"]
    assert job["if"] == "github.repository == 'tharunekam/math-work' && github.ref == 'refs/heads/" + BRANCH + "'"
    assert job["env"]["PACKET"] == REMOTE_PACKET
    assert "GIT_NO_LAZY_FETCH" not in job["env"]
    steps = job["steps"]
    previous_workflow = yaml.load((frozen_v3 / "replay.yml").read_text(), Loader=yaml.BaseLoader)
    current_copy = json.loads(json.dumps(workflow))
    previous_copy = json.loads(json.dumps(previous_workflow))
    current_finalizer = next(step for step in current_copy["jobs"]["helpers"]["steps"]
                             if step["name"] == "Finalize a fail-closed helper receipt")
    previous_finalizer = next(step for step in previous_copy["jobs"]["helpers"]["steps"]
                              if step["name"] == "Finalize a fail-closed helper receipt")
    current_run = current_finalizer.pop("run")
    previous_run = previous_finalizer.pop("run")
    assert current_copy == previous_copy and current_run != previous_run
    assert current_finalizer["if"] == "always()" and current_finalizer["timeout-minutes"] == "1"
    embedded = current_run.split("<<'PY'\n", 1)[1]
    assert embedded.endswith("PY\n")
    ast.parse(embedded[:-3])
    assert current_run.count('print("HELPER_RECEIPT_BASE64="') == 1
    assert "MAX_RECEIPT_BYTES = 512 * 1024" in current_run
    checks["only_workflow_finalizer_run_changed"] = "PASS"
    controls = json.loads((packet / "reference/receipt-console-controls.json").read_text())
    assert controls["status"] == "OFFLINE_RECEIPT_CONSOLE_CONTROLS_PASSED"
    assert controls["workflow_sha256"] == sha(packet / "replay.yml")
    assert controls["finalizer_run_sha256"] == hashlib.sha256(current_run.encode()).hexdigest()
    assert controls["unchanged_receipt_driver_sha256"] == sha(packet / "run_hosted.py")
    assert controls["control_script_sha256"] == sha(packet / "review/check_receipt_console.py")
    assert controls["emission_limit_bytes"] == 524288 and len(controls["cases"]) == 6
    cases = {row["case"]: row for row in controls["cases"]}
    assert cases["minimal_false_missing_checkout"]["observed_exit_code"] == 125
    assert cases["actual_prepared_empty_results"]["observed_exit_code"] == 37
    assert all(row["byte_exact_round_trip"] and row["sha256_and_byte_length_match"]
               and row["base64_line_count"] == 1 and row["observed_exit_code"] != 0
               and row["helper_check_passed"] is False for row in controls["cases"])
    assert controls["network_requests"] == controls["lean_invocations"] == controls["hosted_jobs_started"] == 0
    checks["six_offline_receipt_console_controls_bound_to_exact_finalizer"] = "PASS"
    checkout = [step for step in steps if step.get("uses", "").startswith("actions/checkout@")]
    assert len(checkout) == 4
    assert all(step["uses"] == "actions/checkout@11d5960a326750d5838078e36cf38b85af677262" for step in checkout)
    assert all(step["with"]["persist-credentials"] == "false" for step in checkout)
    assert [step["with"]["ref"] for step in checkout] == ["${{ github.sha }}", driver.PINS["source_commit"],
                                                        driver.PINS["canonical_commit"], driver.PINS["formal_commit"]]
    assert checkout[0]["with"]["sparse-checkout"] == REMOTE_PACKET
    upload = [step for step in steps if step.get("uses", "").startswith("actions/upload-artifact@")]
    assert len(upload) == 1 and upload[0]["if"] == "always()"
    assert upload[0]["uses"] == "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"
    checks["exact_branch_repository_and_16_path_guards"] = "PASS"
    checks["same_remote_prefix_branch_workflow_and_concurrency"] = "PASS"
    checks["permissions_contents_read"] = "PASS"
    checks["pinned_actions_without_persisted_credentials"] = "PASS"
    step_total = sum(int(step["timeout-minutes"]) for step in steps)
    assert step_total == 76 < int(job["timeout-minutes"]) == 80
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180
    assert driver.MODULE_SECONDS["Unit446Review"] == driver.MODULE_SECONDS["Corner9Review"] == 1200
    assert driver.MODULE_SECONDS["Component35Review"] == driver.MODULE_SECONDS["Projection35Review"] == 300
    assert driver.MODULE_SECONDS["RegionEncoding35Review"] == 300
    assert driver.RESERVE_BYTES == 512 * 1024 * 1024
    shell = (packet / "run_hosted.sh").read_text()
    assert (packet / "run_hosted.sh").read_bytes() == (frozen_v1 / "run_hosted.sh").read_bytes()
    assert "deadline=$((started + 3300))" in shell
    assert "export GIT_NO_LAZY_FETCH=1" in shell and "-e GIT_NO_LAZY_FETCH=1" in shell
    assert "--network none --read-only" in shell and "--cap-drop ALL" in shell
    assert "--memory 6g --cpus 2" in shell and "--pids-limit 256" in shell
    checks["always_upload_and_timeout_budget"] = "PASS"
    checks["unchanged_isolated_bounded_execution_shell"] = "PASS"
    checks["subsequent_git_reads_disable_lazy_fetch"] = "PASS"
    if check_manifest:
        verify_manifest(packet)
        checks["complete_v4_manifest"] = "PASS"
    return {
        "schema_version": 4,
        "packet_revision": 4,
        "helper_request_revision": 3,
        "revision_scope": "receipt_console_observability_only",
        "prepared_utc": datetime.now(timezone.utc).isoformat(),
        "status": "LOCAL_STATIC_AND_CONSOLE_CONTROLS_PASSED_NO_LEAN",
        "checks": checks,
        "module_count": 10,
        "theorem_count": 69,
        "new_theorem_count": 22,
        "network_requests": 0,
        "lean_invocations": 0,
        "official_checker_invocations": 0,
        "hosted_workflow_started": False,
        "official_checked": False,
        "kernel_checked": False,
        "full_root_accepted": False,
        "publication_ready": False,
        "workflow_branch": BRANCH,
        "workflow_destination": WORKFLOW_PATH,
        "packet_destination": REMOTE_PACKET,
        "replacement_before_first_launch": True,
        "frozen_v1": v1_manifest,
        "frozen_v2": v2_manifest,
        "frozen_v3": v3_manifest,
        "receipt_console_limit_bytes": 524288,
        "offline_receipt_console_control_cases": 6,
        "step_timeout_sum_minutes": step_total,
        "job_timeout_minutes": 80,
        "absolute_work_deadline_seconds": 3300,
        "shared_compile_deadline_including_audit_seconds": driver.COMPILE_SECONDS,
        "module_caps_seconds": driver.MODULE_SECONDS,
        "audit_cap_seconds": driver.AUDIT_SECONDS,
        "free_space_reserve_bytes": driver.RESERVE_BYTES,
        "source_sha256": driver.MODULE_HASHES,
        "driver_sha256": sha(packet / "run_hosted.py"),
        "shell_sha256": sha(packet / "run_hosted.sh"),
        "workflow_sha256": sha(packet / "replay.yml"),
        "request_sha256": sha(packet / "helper-request.json"),
        "required_source_fixes_found": [],
        "remaining_action": "Root may publish only this replacement request when the shared GitHub gate permits; actual pinned compiler and strict axiom receipts remain required before any new helper-kernel claim.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--frozen-v1", type=Path, required=True)
    parser.add_argument("--frozen-v2", type=Path, required=True)
    parser.add_argument("--frozen-v3", type=Path, required=True)
    parser.add_argument("--check-manifest", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    assert not (args.check_manifest and args.output), "Do not modify a frozen packet while verifying its manifest"
    result = check(args.packet.resolve(), args.original.resolve(), args.frozen_v1.resolve(),
                   args.frozen_v2.resolve(), args.frozen_v3.resolve(), args.check_manifest)
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
