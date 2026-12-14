#!/usr/bin/env python3
"""Focused source review of the actual pre-job GitHub context rejection."""
import ast
import copy
from datetime import datetime, timezone
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import yaml

sys.dont_write_bytecode = True
HERE = Path(__file__).absolute().parent
ROOT = HERE.parents[1]
CHECKS = []


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def check(label, condition, detail=None):
    CHECKS.append({"label": label, "passed": bool(condition), "detail": detail})
    if not condition:
        raise ValueError(label)


def named_contexts(value):
    return {name for expression in re.findall(r"\$\{\{(.*?)\}\}", value, re.S)
            for name in re.findall(r"(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_]*)\.", expression)}


def context_violations(workflow):
    # Exact field availability for this workflow; not a replacement for GitHub's validator.
    job_env = {"github", "needs", "strategy", "matrix", "vars", "secrets", "inputs"}
    step_contexts = job_env | {"job", "runner", "env", "steps"}
    found = []
    for job_id, job in workflow["jobs"].items():
        for key, value in job.get("env", {}).items():
            extra = named_contexts(value) - job_env
            if extra:
                found.append({"key": "jobs." + job_id + ".env." + key, "unavailable_contexts": sorted(extra)})
        for i, step in enumerate(job["steps"]):
            for section in ("env", "with"):
                for key, value in step.get(section, {}).items():
                    extra = named_contexts(value) - step_contexts
                    if extra:
                        found.append({"key": "jobs." + job_id + ".steps[" + str(i) + "]." + section + "." + key,
                                      "unavailable_contexts": sorted(extra)})
    return found


def main():
    old = (HERE / "prepared-workflow-rejected.yml").read_bytes()
    activated = (HERE / "activated-workflow-rejected.yml").read_bytes()
    new = (ROOT / "controls/prepared-workflow.yml").read_bytes()
    check("retained exact reviewed-but-rejected template", binding(old)["sha256"] == "b57b6a76f736d29eecb161d6fea8d705fab5d75e09851807c5171e80394260d4")
    check("retained exact actually rejected activation workflow", binding(activated)["sha256"] == "2635bc6b3316bdd547eeb4930a3bd4c84ddcc7a4269f230afb81ad4583f002b9")
    check("actual activation is original two-placeholder rendering", activated == old.replace(b"@@SOURCE_PACKET_COMMIT@@", b"c8983b21f977b6e584a79f7f6cc7d5622de816a2").replace(b"@@SOURCE_MANIFEST_SHA256@@", b"4d7eb5f14a838fc57d5f0e2a45c611d9f96934e812cf6061329545831c95b1ac"))
    old_w = yaml.load(old, Loader=yaml.BaseLoader)
    new_w = yaml.load(new, Loader=yaml.BaseLoader)
    check("context matcher treats nested properties as a single root", named_contexts("${{ steps.source_guard.outcome }}") == {"steps"})
    original_violations = context_violations(old_w)
    check("documented context rule reproduces both exact pre-job error locations", original_violations == [
        {"key": "jobs.receipt-audit.env.AUDIT_OUTPUT", "unavailable_contexts": ["runner"]},
        {"key": "jobs.receipt-audit.env.AUDIT_WORK", "unavailable_contexts": ["runner"]}])
    actual_lines = activated.decode().splitlines()
    check("UI annotation lines26/27 bind exact offending expressions", actual_lines[25] == "      AUDIT_OUTPUT: ${{ runner.temp }}/e128-d2-audit-output" and actual_lines[26] == "      AUDIT_WORK: ${{ runner.temp }}/e128-d2-audit-work")
    expected = old.decode()
    edits = [
        ("      AUDIT_OUTPUT: ${{ runner.temp }}/e128-d2-audit-output\n      AUDIT_WORK: ${{ runner.temp }}/e128-d2-audit-work\n", ""),
        ("          GH_TOKEN: ${{ github.token }}\n", "          GH_TOKEN: ${{ github.token }}\n          AUDIT_OUTPUT: ${{ runner.temp }}/e128-d2-audit-output\n          AUDIT_WORK: ${{ runner.temp }}/e128-d2-audit-work\n"),
        ("          RECEIPT_AUDIT_OUTCOME: ${{ steps.receipt_audit.outcome }}\n", "          RECEIPT_AUDIT_OUTCOME: ${{ steps.receipt_audit.outcome }}\n          AUDIT_OUTPUT: ${{ runner.temp }}/e128-d2-audit-output\n"),
        ("          path: ${{ env.AUDIT_OUTPUT }}\n", "          path: ${{ runner.temp }}/e128-d2-audit-output\n")]
    for number, (before, after) in enumerate(edits):
        check("single authorized byte edit" + str(number), expected.count(before) == 1)
        expected = expected.replace(before, after, 1)
    check("entire repaired workflow equals only four authorized replacements", expected.encode() == new)
    wanted = copy.deepcopy(old_w)
    job = wanted["jobs"]["receipt-audit"]
    output, work = job["env"].pop("AUDIT_OUTPUT"), job["env"].pop("AUDIT_WORK")
    next(s for s in job["steps"] if s.get("id") == "receipt_audit")["env"].update(AUDIT_OUTPUT=output, AUDIT_WORK=work)
    next(s for s in job["steps"] if s["name"] == "Preserve setup or interrupted-coordinator failure prefixes")["env"]["AUDIT_OUTPUT"] = output
    next(s for s in job["steps"] if s["name"] == "Preserve every new audit report and failure prefix")["with"]["path"] = output
    check("whole parsed YAML differs only by environment location and upload expression", wanted == new_w)
    check("all current expression fields obey documented context availability", context_violations(new_w) == [])
    check("exact two frozen-source placeholders retained", new.count(b"@@SOURCE_PACKET_COMMIT@@") == new.count(b"@@SOURCE_MANIFEST_SHA256@@") == 1)
    check("permissions and trigger unchanged", new_w["permissions"] == old_w["permissions"] == {"contents": "read", "actions": "read"} and new_w["on"] == old_w["on"])
    check("all inline shell/Python executable bodies unchanged", [s["run"] for s in old_w["jobs"]["receipt-audit"]["steps"] if "run" in s] == [s["run"] for s in new_w["jobs"]["receipt-audit"]["steps"] if "run" in s])
    with tempfile.TemporaryDirectory(prefix="context-syntax-", dir=HERE) as tmp:
        for number, step in enumerate(new_w["jobs"]["receipt-audit"]["steps"]):
            if "run" not in step:
                continue
            p = Path(tmp) / (str(number) + ".sh")
            p.write_text(step["run"])
            done = subprocess.run(["bash", "-n", str(p)], capture_output=True)
            check("unchanged Bash block parses" + str(number), done.returncode == 0 and done.stderr == b"")
            for block in re.findall(r"python3 -I - <<'PY'\n(.*?)\nPY", step["run"], re.S):
                ast.parse(block)
                check("unchanged inline Python block parses" + str(number), True)
    manifest_raw = (ROOT / "source-control-manifest.json").read_bytes()
    manifest = json.loads(manifest_raw)
    check("original source manifest not modified by this repair", binding(manifest_raw)["sha256"] == "4d7eb5f14a838fc57d5f0e2a45c611d9f96934e812cf6061329545831c95b1ac")
    source_rows = []
    prefix = "verification/erdos128/session-026b/d2-closeout/"
    for row in manifest["source_files"]:
        p = ROOT / row["path"].removeprefix(prefix)
        actual = binding(p.read_bytes())
        check("reviewed source role unchanged " + row["role"], actual == {k: row[k] for k in actual})
        source_rows.append({"role": row["role"], "path": str(p), **actual})
    claim = (ROOT / "publication/source-freeze-claim.json").read_bytes()
    check("prior source claim unchanged", binding(claim)["sha256"] == "436be9fb5200001522bf054d72dd8f5beaf2713f7851fb3127505f3ffe2b5738")
    patch = "".join(difflib.unified_diff(old.decode().splitlines(keepends=True), new.decode().splitlines(keepends=True),
                                        fromfile="prepared-workflow-rejected.yml", tofile="prepared-workflow.yml"))
    (HERE / "workflow-context-only.patch").write_text(patch)
    annotation = "(Line: 26, Col: 21): Unrecognized named-value: 'runner'. Located at position 1 within expression: runner.temp, (Line: 27, Col: 19): Unrecognized named-value: 'runner'. Located at position 1 within expression: runner.temp"
    result = {"schema_version": 1, "session_id": "sess-20261214-0607-026b", "scope": "d2_full_receipt_closeout_026b",
              "status": "PASS_NARROW_WORKFLOW_CONTEXT_REPAIR", "created_at_utc": datetime.now(timezone.utc).isoformat(),
              "actual_rejected_run": {"id": 49290881966, "activation": "8f4d4dc5ef1c3b5b6dcecbed4ba48954bab840ff",
                                      "source_commit": "c8983b21f977b6e584a79f7f6cc7d5622de816a2", "check_suite_id": 133244999194,
                                      "created_and_completed_utc": "2026-12-14T12:54:16Z", "jobs": 0, "artifacts": 0,
                                      "annotation": annotation, "annotation_source": "Exact GitHub UI annotation observed and supplied by parent; raw API metadata separately preserved by parent."},
              "cause": "runner context is unavailable in job-level env. Both offending expressions were rejected before a runner or reader started.",
              "official_reference": {"url": "https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability",
                                     "rule": "Job-level env excludes runner; step env and step with permit runner.", "consulted_utc": "2026-12-14"},
              "rejected_template": binding(old), "rejected_activation_workflow": binding(activated), "repaired_template": binding(new),
              "minimal_patch": binding(patch.encode()), "six_reviewed_source_files_unchanged": source_rows,
              "checks": CHECKS, "checked_count": len(CHECKS), "failed_checks": [],
              "source_manifest_or_claim_modified": False, "original_parser_or_driver_modified": False,
              "original_archives_downloaded": False, "receipt_readers_executed": False, "new_lean_or_kernel_execution": False,
              "remote_mutation_or_activation": False, "actual_repaired_workflow_success_inferred": False,
              "preserved_test_instrumentation_refusal": "The initial focused matcher also classified nested property components as context roots. The first raw review.stderr is retained; only the test matcher was corrected. Workflow repair and every source role remained unchanged.",
              "limitation": "Focused documented-context/source/syntax regression test only. GitHub must validate the newly rendered activation, and actual receipt authentication remains pending."}
    out = HERE / "workflow-context-repair-review.json"
    with out.open("x") as f:
        f.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "checks": len(CHECKS), "repaired_template": binding(new), "report": binding(out.read_bytes())}, sort_keys=True))


if __name__ == "__main__":
    main()
