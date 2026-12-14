#!/usr/bin/env python3
"""Independently compare bound controls to the authenticated original stock bytes."""
from pathlib import Path
import ast
import copy
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
P = ROOT / "publication/root-r2"
B = P / "bound"
OLD = "verification/e107-reduced-9538/session-1754/publication/root-stock-prep"
NEW = "verification/e107-reduced-9538/session-026b/publication/root-r2"
BASE = "f5696590b986f2ff6dedc72c8b3c08a62df20462"
FORK = "aa3bd4f4085cc9a9f50e91672a4357655a1dd5d2"
SESSION = "sess-20261214-0607-026b"
checks = []


def check(condition, label):
    checks.append({"check": label, "ok": bool(condition)})
    if not condition:
        raise ValueError(label)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    out = ROOT / "contract-review/bound-fork-controls-peer-review.json"
    if out.exists():
        raise FileExistsError("Preserve the prior review")
    report = {"schema": "e107-026b-bound-fork-controls-independent-review-v1",
              "complete": False, "lean_executed": False, "network_requests": False,
              "control_code_executed": False, "source_modified": False, "git_mutation": False}
    try:
        with zipfile.ZipFile(ROOT / "official-stock-review/run-49251552545/full.zip") as z:
            old = {n: z.read("stock-result/provenance/" + n) for n in
                   ("check.py", "bootstrap-runtime.py", "emit-text-evidence.py", "workflow.yml", "request.json")}
        expected_original = {
          "check.py": "4490f7217d0fe892c97da7a70a39cd690eac2d418e7c442c3ae0263382e482f1",
          "bootstrap-runtime.py": "79a99a96210a417ca1bc1d29d4265a260be8a82a5c34a02a9f34e777464374c6",
          "emit-text-evidence.py": "d0f67503cabeeeadb1b59c0462b35c07826715e60f9674198e13a8047ec99bef",
          "workflow.yml": "9651de5401ff5dfbde86816efe9b178f57e66322a0bc01667786f00eaa2e29f5",
          "request.json": "40070ba8a43e8ffaa244ee7b7e649a3c633b02536c6feb2e216b9b45d7df769e"}
        for n, pin in expected_original.items():
            check(identity(old[n])["sha256"] == pin, "Original artifact control exact: " + n)
        driver = (B / "check.py").read_bytes()
        check(driver == old["check.py"].replace(b"sess-20261214-0557-1754", SESSION.encode()),
              "Driver has only the owning-session literal delta")
        for n in ("bootstrap-runtime.py", "emit-text-evidence.py"):
            check((B / n).read_bytes() == old[n], "Byte-identical original policy: " + n)
        for n in ("check.py", "bootstrap-runtime.py", "emit-text-evidence.py"):
            check((B / n).read_bytes() == (P / n).read_bytes(), "Bound/template source equality: " + n)
            ast.parse((B / n).read_text())
            check(True, "Python AST syntax: " + n)
        original = json.loads(old["request.json"])
        enabled_bytes = (B / "request.enabled.json").read_bytes()
        disabled_bytes = (B / "request.disabled.json").read_bytes()
        enabled, disabled = json.loads(enabled_bytes), json.loads(disabled_bytes)
        target = original["candidate"]["path"]
        check(disabled_bytes.replace(b'"enabled": false', b'"enabled": true', 1) == enabled_bytes,
              "Activation is exactly one enabled Boolean byte substitution")
        check(disabled["enabled"] is False and enabled["enabled"] is True,
              "Disabled and enabled variants have their stated status")
        for key in ("schema", "runtime", "execution", "canonical", "reference_recipe", "prerequisite_native_run_id"):
            check(enabled[key] == original[key], "Original request policy unchanged: " + key)
        check(len(enabled["upstream"]["trusted_files"]) == 103 and len(enabled["canonical"]) == 6,
              "Exact109 original body pin inventory")
        upstream = copy.deepcopy(original["upstream"]); upstream["commit"] = BASE
        check(enabled["upstream"] == upstream, "Only current upstream commit changes; all103 pins/tree retained")
        candidate = copy.deepcopy(original["candidate"]); candidate["source_path"] = target
        check(enabled["candidate"] == candidate, "Complete original math/type/hypotheses/source identity preserved")
        source = copy.deepcopy(original["source"])
        source.update(repository="tharunekam/open-math-agents", commit=FORK, path=target)
        check(enabled["source"] == source, "Exact genuine fork source binding; only repository/commit/path change")
        runtime_setup = copy.deepcopy(original["runtime_setup"])
        runtime_setup["recipe"]["path"] = runtime_setup["recipe"]["path"].replace(OLD, NEW)
        check(enabled["runtime_setup"] == runtime_setup, "Runtime bootstrap mode and pins unchanged")
        wf = old["workflow.yml"].decode()
        transformations = [
          ("Exact E107 Root official stock check 1754", "Exact E107 Root clean-fork official stock check 026b"),
          (OLD, NEW), ("e107-root-stock-1754", "e107-root-stock-fork-026b"),
          ("e107-root-stock-text-1754", "e107-root-stock-text-fork-026b"),
          ("e107-root-stock-full-1754", "e107-root-stock-full-fork-026b"),
          (expected_original["check.py"], identity(driver)["sha256"]),
          (original["upstream"]["commit"], BASE), (original["source"]["commit"], FORK),
          (original["source"]["path"], target),
          ("repository: tharunekam/math-work", "repository: tharunekam/open-math-agents")]
        for a, b in transformations:
            check(a in wf, "Reviewed workflow rebind token exists: " + a)
            wf = wf.replace(a, b)
        anchor = '            and .upstream.commit == "' + BASE + '"\n'
        check(wf.count(anchor) == 1, "One exact jq source-binding insertion point")
        wf = wf.replace(anchor, anchor + '            and .source.repository == "tharunekam/open-math-agents"\n' +
                        '            and .source.path == "' + target + '"\n')
        check(wf.encode() == (B / "workflow.yml").read_bytes(),
              "Entire workflow differs only by reviewed identity/path/pin substitutions and stronger source jq pins")
        check((P / "workflow.template.yml").read_bytes().replace(b"__NEW_FORK_HEAD__", FORK.encode()) == wf.encode(),
              "Template binding only substitutes actual fork SHA")
        expected_controls = copy.deepcopy(original["controls"])
        for row in expected_controls:
            row["path"] = row["path"].replace(OLD, NEW)
            row.update(identity((B / Path(row["path"]).name).read_bytes()))
        check(enabled["controls"] == expected_controls, "All4 bound control bytes/SHA256/Git pins exact")
        check(enabled["workflow_path"] == ".github/workflows/e107-root-stock-fork-026b.yml" and
              enabled["workflow_template_path"] == NEW + "/workflow.yml", "Exact workflow installation paths")
        rebind = (ROOT / "upstream-current-rebind/current-canonical-rebind.json").read_bytes()
        rb = enabled["current_upstream_rebind"]
        check(all(rb[k] == v for k, v in identity(rebind).items()), "Actual current-main rebind receipt identity")
        check(rb["fresh_body_hashes_recomputed_locally"] is False and rb["fresh_body_hashes_required_in_hosted_stock_replay"] is True,
              "Fresh109 byte authentication deferred honestly to unchanged driver before/after snapshots")
        prior = copy.deepcopy(original["prerequisite_native_run"])
        for k in ("status", "independent_full_binary_authentication", "full_authentication"):
            prior[k] = enabled["prerequisite_native_run"][k]
        check(prior == enabled["prerequisite_native_run"], "Original native prerequisite only gains actual full-auth status/identity")
        full = enabled["prerequisite_native_run"]["full_authentication"]
        check(full["run_id"] == 49256161156 and full["job_id"] == 151538242817 and
              full["reader_report_sha256"] == "9d543970a3bde5c01064fd474a0e222db3f264d4948e247c83a7bb9bdbe20b82" and
              full["artifact_sha256"] == "cd866f260120198b546f6f235a257251f8a9bb096c339885732c4025f35bb481",
              "Actual already-authenticated native full-auth prerequisite, not invented future acceptance")
        claim = enabled["publication_claim"]
        check(enabled["session_id"] == SESSION and claim["session_id"] == SESSION and
              claim["scope"] == "e107_root_r2_publication_026b" and
              claim["parent_verified_head"] == "13800effa4fd61e7ca54f9dfb2ac8ad5e3b7311e" and
              claim["new_fork_stock_verdict"] == "PENDING" and claim["source_authorship_unchanged"] is True,
              "Exact narrow publishing ownership and pending replay boundary")
        check(set(enabled) == set(original) | {"current_upstream_rebind", "publication_claim"},
              "No unreviewed top-level request fields")
        check(b"__NEW_FORK_HEAD__" not in enabled_bytes + wf.encode(), "No remaining actual-input placeholders")
        binder = (P / "bind_fork.py").read_bytes()
        check(identity(binder)["sha256"] == "103dea34b9cfdc2e368948486a910e58da34ced4266e0f39d98e70cf19ce2804",
              "Reviewed inert local binder exact identity")
        ast.parse(binder)
        report.update(complete=True, status="PASS_BOUND_STOCK_CONTROLS_PENDING_ACTUAL_REPLAY",
            original_stock_run=49251552545, original_stock_head="082fe10af625af3cfbeae20f64412eaffa941213",
            upstream_commit=BASE, fork_commit=FORK,
            fork_parent_and_sole_changed_file="Parent supplies separate genuine Git receipt; this policy-preserving workflow checks exact source commit/path/bytes, not the fork ancestry/diff.",
            resource_and_nonce_type_axiom_gates_unchanged=True,
            driver_only_delta="owning session literal", bootstrap_and_exporter_byte_identical=True,
            current_body_hashes_checked_by_future_driver_before_and_after=True,
            warning_and_timing_stderr_policy="Original output policy unchanged; preserve actual replay diagnostics without zero-warning claim.",
            original_conditional_math_and_four_hypotheses_unchanged=True,
            files=[{"path": n, **identity((B / n).read_bytes())} for n in
                   ("check.py", "bootstrap-runtime.py", "emit-text-evidence.py", "workflow.yml", "request.disabled.json", "request.enabled.json", "binding.json")])
    except Exception as exc:
        report["error"] = type(exc).__name__ + ": " + str(exc)
    report["checks"] = checks
    report["check_count"] = len(checks)
    report["failed_checks"] = sum(not x["ok"] for x in checks)
    out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"complete": report["complete"], "checks": len(checks), "error": report.get("error"),
                      "report": str(out), **identity(out.read_bytes())}, sort_keys=True))
    return 0 if report["complete"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
