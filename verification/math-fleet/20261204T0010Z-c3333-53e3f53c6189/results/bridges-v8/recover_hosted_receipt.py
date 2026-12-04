#!/usr/bin/env python3
"""Recover a real hosted helper receipt; never manufacture proof acceptance.

The workflow prints one bounded, hashed Base64 receipt, including on failure.
This reader binds those exact bytes to observed run/job metadata and the frozen
helper request. A well-formed false receipt is retained as a failure result.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
from pathlib import Path
import re


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def save_exact(path: Path, data: bytes) -> None:
    require(not path.is_symlink(), f"Refusing symlink: {path}")
    if path.exists():
        require(path.read_bytes() == data, f"Refusing different existing file: {path}")
    else:
        path.write_bytes(data)


def recover(log: bytes) -> tuple[bytes, dict, int]:
    text = log.decode("utf-8")
    # Match actual output lines, not echoed workflow source or arbitrary text.
    prefix = r"(?:\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+)?"
    fields = {}
    patterns = {
        "SHA256": r"[0-9a-f]{64}",
        "BYTES": r"[0-9]+",
        "BASE64": r"[A-Za-z0-9+/]*={0,2}",
    }
    for name, pattern in patterns.items():
        values = re.findall(r"^" + prefix + "HELPER_RECEIPT_" + name
                            + "=(" + pattern + r")\r?$", text, re.MULTILINE)
        require(len(values) == 1, f"Expected exactly one actual {name} line; got {len(values)}")
        fields[name] = values[0]
    exits = re.findall(r"^" + prefix + r"HELPER_FINALIZER_EXIT=(-?[0-9]+)\r?$",
                       text, re.MULTILINE)
    require(len(exits) == 1, "Expected exactly one actual finalizer-exit line")
    expected_size = int(fields["BYTES"])
    require(0 < expected_size <= 512 * 1024, "Receipt size outside workflow bound")
    require(len(fields["BASE64"]) == 4 * ((expected_size + 2) // 3), "Base64 length mismatch")
    raw = base64.b64decode(fields["BASE64"], validate=True)
    require(len(raw) == expected_size, "Receipt decoded length mismatch")
    require(digest(raw) == fields["SHA256"], "Receipt SHA256 mismatch")
    receipt = json.loads(raw)
    require(isinstance(receipt, dict), "Receipt is not a JSON object")
    return raw, receipt, int(exits[0])


def assess(receipt: dict, request: dict, run: dict, job: dict,
           commit: str, finalizer_exit: int, expected: dict) -> dict:
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Invalid expected commit")
    require(all(isinstance(x, dict) for x in (receipt, request, run, job, expected)),
            "Expected flat JSON objects, not connector envelopes")
    require(run.get("head_sha") == commit, "Observed run is for another commit")
    require(job.get("head_sha") == commit, "Observed job lacks the exact expected head")
    require(run.get("id") == expected["run_id"] and job.get("id") == expected["job_id"],
            "Unexpected run or job identity")
    require(job.get("run_id") == run.get("id"), "Job belongs to another run")
    require(run.get("repository", {}).get("full_name") == expected["repository"],
            "Observed run is for another repository")
    require(run.get("head_branch") == job.get("head_branch") == expected["branch"],
            "Observed run/job is for another branch")
    require(run.get("path") == expected["workflow_path"], "Unexpected workflow path")
    require(run.get("name") == job.get("workflow_name") == expected["workflow_name"],
            "Unexpected workflow name")
    require(job.get("name") == expected["job_name"], "Unexpected job name")
    require(run.get("run_attempt") == job.get("run_attempt") == expected["run_attempt"],
            "Unexpected workflow attempt")
    require(run.get("event") == "push", "Expected the branch push run")
    require(run.get("status") == job.get("status") == "completed", "Run/job is not completed")
    names = [name for module in request["modules"] for name in module["declarations"]]
    source_hashes = {module["name"]: module["sha256"] for module in request["modules"]}
    reports = receipt.get("axioms", {})
    raw_ledger = receipt.get("compile_ledger")
    ledger = raw_ledger if isinstance(raw_ledger, dict) else {}
    raw_rows = ledger.get("modules")
    rows = raw_rows if isinstance(raw_rows, list) and all(isinstance(x, dict) for x in raw_rows) else []
    raw_audit = ledger.get("audit")
    audit = raw_audit if isinstance(raw_audit, dict) else {}
    raw_heads = ledger.get("dependency_heads")
    heads = raw_heads if isinstance(raw_heads, dict) else {}
    audit_source = ("".join("import " + module["name"] + "\n" for module in request["modules"])
                    + "\n" + "".join("#check " + name + "\n#print axioms " + name + "\n" for name in names))
    def compiled(row, source_hash):
        return (row.get("kernel_compile_success") is True and row.get("exit_code") == 0
                and row.get("stopped_for") is None and row.get("source_sha256") == source_hash
                and row.get("compiler_errors") == [] and row.get("json_parse_error_lines") == []
                and re.fullmatch(r"[0-9a-f]{64}", str(row.get("olean_sha256", ""))) is not None)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    gates = {
        "well_formed_compile_ledger": isinstance(raw_ledger, dict) and isinstance(raw_rows, list)
            and all(isinstance(x, dict) for x in raw_rows) and isinstance(raw_audit, dict)
            and isinstance(raw_heads, dict),
        "receipt_scope_is_conditional_helpers": receipt.get("research_helpers_only") is True,
        "no_official_or_full_target_claim": all(receipt.get(key) is False for key in
            ("official_checked", "official_tools_check_sh_run", "full_root_accepted", "publication_ready")),
        "receipt_reports_success": receipt.get("helper_check_passed") is True,
        "run_and_job_success": run.get("conclusion") == job.get("conclusion") == "success",
        "finalizer_exit_zero": finalizer_exit == 0,
        "helper_exit_zero": receipt.get("exit_code") == 0,
        "exact_request_revision": receipt.get("packet_revision") == request["packet_revision"],
        "exact_pins": receipt.get("pins") == request["pins"],
        "exact_source_hashes": receipt.get("source_sha256") == source_hashes,
        "exact_source_commit": receipt.get("evidence_commit") == commit,
        "exact_module_count": receipt.get("module_count") == len(request["modules"]),
        "exact_theorem_count": receipt.get("theorem_count") == len(names),
        "all_expected_axiom_reports": isinstance(reports, dict) and set(reports) == set(names),
        "only_allowed_axioms": isinstance(reports, dict) and all(
            isinstance(value, list) and set(value) <= allowed for value in reports.values()),
        "no_missing_duplicate_or_bad_reports": all(receipt.get(key) == [] for key in
            ("missing_axiom_reports", "duplicate_axiom_reports", "audit_json_parse_error_lines")),
        "kernel_pins_and_axioms_reported_success": all(receipt.get(key) is True for key in
            ("kernel_compile_success", "pinned_inputs_verified", "axioms_allowed")),
        "exact_compile_order": [row.get("module") for row in rows] == list(source_hashes),
        "all_module_receipts_success": len(rows) == len(source_hashes) and all(
            compiled(row, source_hashes.get(row.get("module")))
            for row in rows),
        "audit_compiled": ledger.get("all_modules_compiled") is True
            and audit.get("module") == expected["audit_module"]
            and compiled(audit, digest(audit_source.encode())),
        "runtime_pins_and_sources_verified": ledger.get("runtime_pins_verified") is True
            and ledger.get("source_hashes_verified") is True,
        "mathlib_pin_verified": heads.get("mathlib")
            == request["pins"]["mathlib_commit"],
    }
    return {"gates": gates, "passed": all(gates.values()),
            "failed_gates": [key for key, value in gates.items() if not value],
            "observed_compiled_modules": [row.get("module") for row in rows
                if row.get("kernel_compile_success") is True],
            "module_failures": [row for row in rows if row.get("kernel_compile_success") is not True],
            "axiom_reports": len(reports) if isinstance(reports, dict) else 0}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("logs", "request", "run", "job", "identity", "commit", "output"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    paths = {name: Path(getattr(args, name)) for name in ("logs", "request", "run", "job", "identity")}
    data = {name: path.read_bytes() for name, path in paths.items()}
    raw, receipt, finalizer_exit = recover(data["logs"])
    output = Path(args.output)
    require(not output.is_symlink(), "Refusing output-directory symlink")
    output.mkdir(parents=True, exist_ok=True)
    # Keep the exact real receipt even when provenance or ledger validation fails.
    save_exact(output / "research-helper-receipt.json", raw)
    request, run, job, expected = [json.loads(data[name]) for name in ("request", "run", "job", "identity")]
    try:
        result = assess(receipt, request, run, job, args.commit, finalizer_exit, expected)
    except (ValueError, TypeError, KeyError, AttributeError) as exc:
        result = {"gates": {"valid_metadata_and_schema": False}, "passed": False,
                  "validation_error": str(exc), "failed_gates": ["valid_metadata_and_schema"]}
    result["gates"]["exact_request_bytes"] = receipt.get("request_sha256") == digest(data["request"])
    result["passed"] = all(result["gates"].values())
    result["failed_gates"] = [key for key, value in result["gates"].items() if not value]
    run_meta = run if isinstance(run, dict) else {}
    job_meta = job if isinstance(job, dict) else {}
    steps = job_meta.get("steps")
    valid_steps = isinstance(steps, list) and bool(steps) and all(isinstance(x, dict) for x in steps)
    result.update({"kind": "hosted_conditional_helper_receipt_recovery", "commit": args.commit,
                   "run_id": run_meta.get("id"), "job_id": job_meta.get("id"),
                   "run_url": run_meta.get("html_url"), "job_url": job_meta.get("html_url"),
                   "receipt_bytes": len(raw), "receipt_sha256": digest(raw),
                   "input_sha256": {name: digest(value) for name, value in data.items()},
                   "finalizer_exit": finalizer_exit,
                   "official_checked": False, "full_root_accepted": False,
                   "publication_ready": False,
                   "expected_identity": expected,
                   "job_step_summary_complete": valid_steps and all(
                       x.get("status") == "completed" for x in steps),
                   "job_step_summary_used_as_acceptance_evidence": False,
                   "acceptance_evidence": "Exact timestamped receipt bytes, pinned request, compile and axiom ledger, and completed run/job identity; partial job step summaries are recorded separately."})
    save_exact(output / "receipt-readback.json", (json.dumps(result, indent=2) + "\n").encode())
    print(json.dumps(result, indent=2))
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
