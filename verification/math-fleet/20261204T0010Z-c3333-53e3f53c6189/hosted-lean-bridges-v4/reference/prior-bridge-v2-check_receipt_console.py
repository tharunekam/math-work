#!/usr/bin/env python3
"""Check the unchanged finalizer with the new bridge request and failure receipt.

The real prepared-driver case calls only its receipt mode with empty results.
Other cases use labeled temporary stubs. No Lean, network, hosted workflow,
source mutation or proof acceptance is involved.
"""
from __future__ import annotations

import argparse
import ast
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import yaml


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def finalizer(workflow_path):
    workflow = yaml.load(workflow_path.read_text(), Loader=yaml.BaseLoader)
    job = workflow["jobs"]["helpers"]
    matches = [step for step in job["steps"] if step["name"] == "Finalize a fail-closed helper receipt"]
    assert len(matches) == 1
    step = matches[0]
    assert step["if"] == "always()" and step["timeout-minutes"] == "1"
    run = step["run"]
    body = run.split("<<'PY'\n", 1)[1]
    assert body.endswith("PY\n")
    ast.parse(body[:-3])
    assert run.count('print("HELPER_RECEIPT_BASE64="') == 1
    assert "MAX_RECEIPT_BYTES = 512 * 1024" in run
    uploads = [step for step in job["steps"] if step.get("uses", "").startswith("actions/upload-artifact@")]
    assert len(uploads) == 1 and uploads[0]["if"] == "always()"
    return run, job["env"]["PACKET"]


def control(packet, run, remote_packet, name, expected_exit, setup):
    with tempfile.TemporaryDirectory(prefix="lean-bridges-console-control-", dir=packet.parent) as temporary:
        workspace = Path(temporary)
        results = workspace / "results"
        results.mkdir()
        hosted = workspace / "evidence" / remote_packet
        info = setup(results, hosted)
        env = dict(os.environ, PACKET=remote_packet,
                   RECEIPT_CONSOLE_PRIVATE_CONTROL="PRIVATE_CANARY_MUST_NOT_BE_EMITTED")
        process = subprocess.run(["bash", "-c", run], cwd=workspace, env=env,
                                 capture_output=True, text=True, timeout=55, check=False)
        assert process.returncode == expected_exit, (name, process.returncode, process.stderr)
        assert "PRIVATE_CANARY_MUST_NOT_BE_EMITTED" not in process.stdout + process.stderr
        values = {}
        for prefix in ["HELPER_RECEIPT_BASE64=", "HELPER_RECEIPT_SHA256=",
                       "HELPER_RECEIPT_BYTES=", "HELPER_FINALIZER_EXIT="]:
            matching = [line[len(prefix):] for line in process.stdout.splitlines() if line.startswith(prefix)]
            assert len(matching) == 1, (name, prefix, len(matching))
            values[prefix] = matching[0]
        emitted = base64.b64decode(values["HELPER_RECEIPT_BASE64="], validate=True)
        actual = (results / "research-helper-receipt.json").read_bytes()
        assert emitted == actual and len(actual) <= 512 * 1024
        assert digest(actual) == values["HELPER_RECEIPT_SHA256="]
        assert len(actual) == int(values["HELPER_RECEIPT_BYTES="])
        assert int(values["HELPER_FINALIZER_EXIT="]) == expected_exit
        receipt = json.loads(actual)
        assert receipt["helper_check_passed"] is False
        assert all(receipt.get(key, False) is False for key in ["official_checked", "full_root_accepted", "publication_ready"])
        if "expected_status" in info:
            assert receipt["status"] == info["expected_status"]
        if name == "actual_prepared_empty_results":
            assert receipt["kernel_compile_success"] is False
            assert receipt["packet_revision"] == 2 and receipt["module_count"] == 12
            assert receipt["theorem_count"] == len(receipt["missing_axiom_reports"]) == 189
            assert receipt["packet_kind"] == "hosted_lean_bridges"
            assert receipt["new_theorem_count"] == 136 and receipt["dependency_theorem_count"] == 53
            assert receipt["exit_code"] == 37
            assert "console_receipt_fallback" not in receipt
        original_preserved = False
        if "preserved_name" in info:
            original = (results / info["preserved_name"]).read_bytes()
            assert original == info["preserved_bytes"]
            original_preserved = True
        if name == "oversized_receipt":
            assert receipt["original_receipt_bytes"] == len(info["preserved_bytes"])
            assert receipt["original_receipt_sha256"] is None
            assert receipt["original_receipt_hash_not_computed"] is True
        return {"case": name, "driver_fixture": info["driver_fixture"],
                "expected_exit_code": expected_exit, "observed_exit_code": process.returncode,
                "explicit_nonzero_exit_preserved": expected_exit != 0,
                "base64_line_count": 1, "byte_exact_round_trip": True,
                "sha256_and_byte_length_match": True, "receipt_sha256": digest(actual),
                "receipt_bytes": len(actual), "helper_check_passed": False,
                "status": receipt.get("status"), "original_artifact_preserved": original_preserved,
                "private_environment_canary_absent": True}


def status_files(results, value=0):
    (results / "helper.exit").write_text(str(value) + "\n")
    (results / "execution.exit").write_text(str(value) + "\n")


def stub(hosted, body):
    hosted.mkdir(parents=True)
    source = "from pathlib import Path\nimport json\nimport sys\nr = Path('results')\n" + body
    (hosted / "run_hosted.py").write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    packet = args.packet.resolve()
    run, remote_packet = finalizer(packet / "replay.yml")

    def missing(results, hosted):
        return {"driver_fixture": "absent_checkout", "expected_status": "CHECKOUT_OR_SETUP_FAILED"}

    def real_empty(results, hosted):
        status_files(results, 37)
        hosted.parent.mkdir(parents=True)
        hosted.symlink_to(packet, target_is_directory=True)
        return {"driver_fixture": "actual_bridge_v2_receipt_driver_with_empty_results"}

    cases = [("minimal_false_missing_checkout", 125, missing),
             ("actual_prepared_empty_results", 37, real_empty)]
    rows = [control(packet, run, remote_packet, name, code, setup) for name, code, setup in cases]
    result = {"schema_version": 1, "status": "OFFLINE_RECEIPT_CONSOLE_CONTROLS_PASSED",
              "checked_utc": datetime.now(timezone.utc).isoformat(),
              "workflow_sha256": digest((packet / "replay.yml").read_bytes()),
              "finalizer_run_sha256": digest(run.encode()),
              "receipt_driver_sha256": digest((packet / "run_hosted.py").read_bytes()),
              "control_script_sha256": digest(Path(__file__).read_bytes()),
              "emission_limit_bytes": 512 * 1024, "cases": rows,
              "network_requests": 0, "lean_invocations": 0, "hosted_jobs_started": 0,
              "kernel_checked": False, "official_checked": False, "full_root_accepted": False,
              "scope": "Receipt-byte observability and failure-exit controls only; no proof compilation or acceptance."}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
