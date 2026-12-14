#!/usr/bin/env python3
"""Independent static/control and bounded format review, not an artifact verdict."""

from __future__ import annotations

import ast
import copy
from datetime import datetime
import gzip
import hashlib
import itertools
import json
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import zipfile


BASE = Path(__file__).resolve().parent
WORKSPACE = BASE.parents[1]
AUTHOR = WORKSPACE / "audit/group0-artifact-df99"
SNAPSHOT = BASE / "authenticate-reviewed-snapshot.py"
AUTH_SHA = "53fd09047061b0ca7f142d01b1822c6a8086c474359ab8d5a1331ea3c1343aba"
ACTIVATION = "98b1876804f7b45cf6fa50340a866d4ae684c423"
checks = []


def check(condition, message):
    checks.append({"check": message, "passed": bool(condition)})
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_show(repository, ref, path):
    return subprocess.check_output(["git", "-C", str(repository), "show", ref + ":" + path])


def main():
    source = SNAPSHOT.read_bytes()
    check(sha(source) == AUTH_SHA, "Reviewed immutable authenticator snapshot")
    check((AUTHOR / "authenticate.py").read_bytes() == source, "Author source is still the reviewed snapshot")
    module = runpy.run_path(str(SNAPSHOT), run_name="independent_reader_review")
    tree = ast.parse(source)
    check(module["ALLOWED"] == {"propext", "Classical.choice", "Quot.sound"}, "Exact standard-axiom allowlist")
    for name, expected in module["PINS"].items():
        check(sha((AUTHOR / "frozen-gate" / name).read_bytes()) == expected, "Frozen reviewer pin: " + name)
    request = json.loads((AUTHOR / "frozen-gate/source-request.json").read_bytes())
    gate = "verification/e107-reduced-9538/session-df99/group0/gate"
    controls = {"source-check.py": gate + "/check.py", "source-request.json": gate + "/request.json",
                "source-workflow.yml": request["workflow_path"]}
    for local, committed in controls.items():
        check(git_show(WORKSPACE / "e107", ACTIVATION, committed) ==
              (AUTHOR / "frozen-gate" / local).read_bytes(), "Actual activation control matches: " + local)
    sources = request["stages"] + request["validation_sources"]
    for row in sources:
        data = git_show(WORKSPACE / "e107", ACTIVATION, row["source_path"])
        check(module["fp_bytes"](data) == module["pin_of"](row), "Actual activation source matches: " + row["id"])
    check(len(sources) == len({r["module"] for r in sources}) == 10, "Exactly ten distinct candidate/validation modules")
    check([r["id"] for r in request["stages"]] == ["root", "quadrant", "intermediate", "leaf00", "leaf01", "leaf02"], "Six exact stock stages")
    check([r["hypothesis_count"] for r in request["stages"]] == [4, 2, 3, 0, 0, 0], "Exact original premise counts")
    check(len(request["audits"]) == 4 and sum(len(a["examples"]) for a in request["audits"]) == 16,
          "Exactly sixteen generated literal type examples")
    check(sum(len(a["axiom_names"]) for a in request["audits"]) == 28, "Exactly twenty-eight named axiom audits")
    trusted = request["upstream"]["trusted_files"] + request["canonical"]
    check(len(trusted) == 109 and len(request["upstream"]["trusted_files"]) == 103 and len(request["canonical"]) == 6,
          "Exactly 103 trusted files and six canonical ancestors")
    upstream_commit = request["upstream"]["commit"]
    tree_rows = subprocess.check_output([
        "git", "-C", str(WORKSPACE / "open-math-agents"), "ls-tree", "-rz", upstream_commit,
        "--", *[r["path"] for r in trusted],
    ]).split(b"\0")
    actual_tree = {}
    for line in tree_rows:
        if line:
            meta, path = line.split(b"\t", 1)
            mode, kind, blob = meta.decode().split()
            actual_tree[path.decode()] = {"mode": mode, "kind": kind, "blob": blob}
    check(set(actual_tree) == {r["path"] for r in trusted}, "Trusted source inventory equals actual canonical Git tree")
    for row in trusted:
        check(actual_tree[row["path"]]["kind"] == "blob" and actual_tree[row["path"]]["blob"] == row["git_blob"],
              "Actual upstream trusted blob: " + row["path"])
    original_lakefile = git_show(WORKSPACE / "lean-runtime/formal-conjectures", request["runtime"]["commit"], "lakefile.toml")
    check(original_lakefile == (AUTHOR / "frozen-gate/formal-lakefile.toml").read_bytes(),
          "Frozen formal lakefile equals exact runtime Git commit")
    live = json.loads((AUTHOR / "live-run-binding.json").read_bytes())
    check((live["activation_commit"], live["run_id"], live["attempt"], live["workflow_id"], live["job_id"]) ==
          (ACTIVATION, 49215516278, 1, 453009188, 151404930457), "Actual Group0 run binding remains exact")
    check(live["artifact_id"] is None and live["artifact_authentication_performed"] is False and live["group0_closed"] is False,
          "Preparation does not infer an actual artifact or theorem acceptance")

    gate_listing = subprocess.check_output(["git", "-C", str(WORKSPACE / "e107"), "ls-tree", "-rz", ACTIVATION, "--", gate])
    gate_paths = [line.split(b"\t", 1)[1].decode() for line in gate_listing.split(b"\0") if line]
    visible_gate_paths = [p for p in gate_paths if not any(c.startswith(".") for c in PurePosixPath(p[len(gate) + 1:]).parts)]
    check(sum(p.endswith("/gate/request.json") for p in visible_gate_paths) == 1,
          "Current uploaded gate has one unambiguous packaging anchor")
    historical_summary = json.loads((BASE / "historical-group366-summary.json").read_bytes())
    historical_jobs = json.loads((BASE / "historical-group366-jobs.json").read_bytes())
    historical_members = json.loads(gzip.decompress((BASE / "historical-group366-result-members.json.gz").read_bytes()))
    historical_gate = "verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate"
    historical_gate_rows = subprocess.check_output([
        "git", "-C", str(WORKSPACE / "e107"), "ls-tree", "-rz", historical_summary["github_sha"], "--", historical_gate,
    ]).split(b"\0")
    historical_gate_files = [x for x in historical_gate_rows if x]
    check(len(historical_members) + 1 + len(historical_gate_files) == 363,
          "Actual historical 363-member shape equals result inventory, checksum list and exact uploaded gate")
    check(len(historical_summary["commands"]) == 34 and len(historical_summary["native"]) == 14
          and len(historical_summary["stock"]) == 6, "Historical format has the same 6/14/34 shape")
    check(sum(r["bytes"] for r in historical_members) < 1024**3,
          "Historical real artifact uncompressed file sizes fit stream resource bounds")

    # Execute the exact nested reader helper against three authentic historical
    # receipt formats. This is parser compatibility, never Group0 proof evidence.
    command_ast = next(n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == "check_command")
    isolated = ast.Module(body=[command_ast], type_ignores=[])
    ast.fix_missing_locations(isolated)
    samples = [historical_summary["commands"][i] for i in (0, 6, 7)]
    job = next(j for j in historical_jobs["jobs"] if j["id"] == 150542068478)
    result_root = PurePosixPath(historical_summary["commands"][0]["argv"][3]).parents[2]
    sample_bytes = {}
    for record in samples:
        for suffix in ("json", "stdout", "stderr", "resources"):
            name = record["label"] + "." + suffix
            sample_bytes["raw/" + name] = (BASE / "historical-format-samples" / name).read_bytes()

    def exercise(record, payload, expected=None):
        expected = expected or record
        environment = dict(module)
        environment.update(by_label={record["label"]: record},
                           read_json=lambda name: module["strict_json"](payload[name]),
                           raw=lambda name: payload[name],
                           fingerprint=lambda name: module["fp_bytes"](payload[name]),
                           result_root=result_root, resource_rows=[], command_utc=[], job=job)
        exec(compile(isolated, str(SNAPSHOT), "exec"), environment)
        environment["check_command"](record, expected["label"], expected["argv"], PurePosixPath(expected["cwd"]), expected["timeout_seconds"])

    for record in samples:
        exercise(record, sample_bytes)
        check(True, "Actual historical command format accepted: " + record["label"])
    failure_cases = []
    base = samples[1]
    for label, field, value in (
        ("nonzero_exit", "exit_code", 1),
        ("incomplete_command", "completed", False),
        ("wrong_timeout", "timeout_seconds", base["timeout_seconds"] + 1),
        ("wrong_cwd", "cwd", base["cwd"] + "/other"),
        ("wrong_command", "argv", base["argv"] + ["--unexpected"]),
        ("missing_timeout_wrapper", "executed_argv", base["executed_argv"][4:]),
        ("wrong_stream_hash", "stdout_sha256", "0" * 64),
        ("out_of_job_timestamp", "utc", "2020-01-01T00:00:00+00:00"),
        ("inconsistent_wall_duration", "seconds", base["seconds"] + 10),
    ):
        mutated = copy.deepcopy(base)
        mutated[field] = value
        payload = dict(sample_bytes)
        payload["raw/" + mutated["label"] + ".json"] = json.dumps(mutated).encode()
        try:
            exercise(mutated, payload, base)
        except (ValueError, KeyError) as error:
            failure_cases.append({"case": label, "rejected": True, "reason": str(error)})
        else:
            failure_cases.append({"case": label, "rejected": False})
        check(failure_cases[-1]["rejected"], "Reject malformed command: " + label)
    mutated = copy.deepcopy(base)
    payload = dict(sample_bytes)
    resource_name = mutated["resources"]
    payload[resource_name] = payload[resource_name].replace(b"Exit status: 0", b"Exit status: 1")
    mutated["resources_sha256"] = sha(payload[resource_name])
    payload["raw/" + mutated["label"] + ".json"] = json.dumps(mutated).encode()
    try:
        exercise(mutated, payload, base)
    except ValueError as error:
        failure_cases.append({"case": "nonzero_measured_exit_with_rebound_hash", "rejected": True, "reason": str(error)})
    else:
        failure_cases.append({"case": "nonzero_measured_exit_with_rebound_hash", "rejected": False})
    check(failure_cases[-1]["rejected"], "Reject nonzero measured exit even when its stream hash is consistently rebound")

    info = zipfile.ZipInfo("unsafe\0hidden")
    check(info.filename != info.orig_filename, "Python ZIP NUL normalization is real")
    check("info.orig_filename == info.filename" in source.decode(), "Reader rejects ZIP NUL normalization before safe path use")
    check('n.startswith(("result/setup/", "setup/"))' in source.decode(), "Missing-summary branch retains root-level setup diagnostics")
    check('zip-entry-inventory.json.gz' in source.decode(), "All ZIP directory and file entries are separately inventoried")
    for text in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}'):
        try:
            module["strict_json"](text)
        except ValueError:
            check(True, "Malformed JSON rejected: " + text)
        else:
            check(False, "Malformed JSON accepted: " + text)

    incomplete = next(n for n in ast.walk(tree) if isinstance(n, ast.If)
                      and 'summary["complete"] is True' in ast.get_source_segment(source.decode(), n.test))
    expression = compile(ast.Expression(incomplete.test), str(SNAPSHOT), "eval")
    for flags in itertools.product((False, True), repeat=3):
        state = dict(zip(("complete", "stock_sequence_accepted", "strict_native_sequence_accepted"), flags))
        actual = eval(expression, {"summary": state})
        check(actual == (not all(flags)), "Incomplete driver flags remain nonacceptance: " + repr(flags))
    success_updates = [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                       and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name)
                       and n.func.value.id == "report" and n.func.attr == "update"
                       and any(k.arg == "complete" and isinstance(k.value, ast.Constant) and k.value.value is True for k in n.keywords)]
    check(len(success_updates) == 1, "Only one report acceptance transition exists, after complete stock/native loops")
    check('if report["failure"] is not None:' in source.decode()
          and 'strict_native_sequence_accepted=False, group0_closed=False' in source.decode(),
          "Failure cleanup explicitly resets every theorem acceptance flag")
    check((AUTHOR / "authenticate.py").read_bytes() == source, "Reviewed author source unchanged through review")

    report = {
        "schema": "group0-authenticator-independent-review-v1",
        "session_id": "sess-20261214-0410-df99",
        "reviewed_authenticator_sha256": AUTH_SHA,
        "reviewed_authenticator_bytes": len(source),
        "activation_commit": ACTIVATION,
        "run_id": 49215516278,
        "attempt": 1,
        "job_id": 151404930457,
        "status": "INDEPENDENT_READER_REVIEW_PASS_ACTUAL_ARTIFACT_PENDING",
        "checks": len(checks), "failed_checks": sum(not r["passed"] for r in checks),
        "actual_artifact_authentication_performed": False,
        "new_lean_execution": False,
        "group0_closed": False,
        "prior_run_acceptance_borrowed": False,
        "historical_data_use": "Only authentic archive-layout and command-parser compatibility; no Group0 theorem evidence.",
        "historical_result_files": len(historical_members),
        "historical_result_uncompressed_bytes": sum(r["bytes"] for r in historical_members),
        "historical_uploaded_gate_files": len(historical_gate_files),
        "current_uploaded_gate_files": len(visible_gate_paths),
        "actual_historical_command_formats_tested": 3,
        "negative_command_cases": failure_cases,
        "manual_review": {
            "external_direct_metadata_run_attempt_job_origin_and_digest_bound": True,
            "actual_activation_git_controls_and_ten_sources_bound": True,
            "full_uploaded_gate_tree_and_result_checksum_inventories_bound": True,
            "trusted_source_runtime_lock_package_and_project_invariants_bound": True,
            "complete_6_14_16_28_34_stock_native_type_axiom_command_coverage": True,
            "ordered_actual_source_positioned_axioms_standard_only": True,
            "canonical_seed_and_native_source_import_object_sidecars_bound": True,
            "missing_or_incomplete_receipts_exit_without_acceptance": True,
            "exceptions_and_final_zip_changes_reset_acceptance": True,
            "success_inferred_from_actions_status_only": False,
        },
        "resolved_diagnostic_finding": "Missing-summary flat setup/ entries are now retained; final patch changed no acceptance condition.",
        "remaining_blocking_findings": [],
        "limits": [
            "Actual Group0 artifact, final metadata, and final artifact ID are pending.",
            "Run the reviewed reader with the frozen live Group0 invocation and fresh independent GitHub API metadata.",
            "The raw ZIP and metadata are external trusted observations supplied by the operator; this reader does not retrieve them itself.",
            "Historical Group366 data established parser/packaging compatibility only.",
        ],
    }
    (BASE / "review.json").write_text(json.dumps(report, indent=2) + "\n")
    (BASE / "checks.json").write_text(json.dumps(checks, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "checks", "failed_checks", "reviewed_authenticator_sha256", "current_uploaded_gate_files", "historical_uploaded_gate_files")}, indent=2))


if __name__ == "__main__":
    main()
