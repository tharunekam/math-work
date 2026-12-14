#!/usr/bin/env python3
"""Synthetic rejection checks only; these are never Lean proof evidence."""
import copy
import io
import json
from pathlib import Path
import tarfile
import unittest
import reconcile as r

if "REQUEST_RAW" not in globals():
    REQUEST_RAW = (Path(__file__).resolve().parent.parent / "gate/request.json").read_bytes()
REQUEST = r.read_request(REQUEST_RAW)


def fixture(module):
    """Structurally complete invented data; no claim of a real checker execution."""
    type_messages = [{"severity": "information", "data":
        name + " : Erdos1052.IsUnitaryPerfect n → (p ^ 2 ∣ n ↔ p = 53) → True"}
        for name in REQUEST["audits"]]
    axioms = {name: sorted(r.ALLOWED) for name in REQUEST["audits"]}
    messages = type_messages + [{"severity": "information", "data":
        "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"}
        for name in REQUEST["audits"]]
    audit = ("\n".join(json.dumps(x) for x in messages) + "\n").encode()
    fields = list(r.CONTROLS) + [
        ("formal", REQUEST["formal_source"]["path"], 1,
         REQUEST["formal_source"]["sha256"], REQUEST["formal_source"]["git_blob"]),
        ("formal", "lake-manifest.json", 3152,
         "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9",
         "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6"),
        ("formal", "lean-toolchain", 25,
         "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71",
         "a8afa7d1b02d96f0671eba854a8dc4b416beb473"),
    ] + [(x["repository"], x["path"], 1, x["sha256"], x["git_blob"]) for x in REQUEST["modules"]]
    bindings = {
        "heads": {"evidence": r.ACTIVATION, "original": r.ORIGINAL,
                  "canonical": REQUEST["canonical_commit"], "formal": r.FORMAL, "mathlib": r.MATHLIB},
        "package_pins": dict(r.PACKAGES),
        "binaries": {n: {"path": r.BIN + n, "sha256": r.sha(n.encode())} for n in ["lean", "leanchecker"]},
        "files": [{"repository": repo, "path": path, "bytes": size, "sha256": digest, "git_blob": git_blob}
                  for repo, path, size, digest, git_blob in fields],
    }
    sources = [{**entry, "bytes": 1} for entry in REQUEST["modules"]]
    staged = [{"path": x["module"].replace(".", "/") + ".lean", "bytes": 1,
               "sha256": x["sha256"], "git_blob": x["git_blob"]} for x in sources]
    staged += [{"path": "EndpointAuditA0bd.lean", "bytes": 2984, "sha256": r.AUDIT_SHA, "git_blob": r.AUDIT_BLOB}]
    objects = [{"path": entry["module"].replace(".", "/") + ".olean" + suffix,
                "bytes": 1, "sha256": r.sha(b"x")}
               for i, entry in enumerate(REQUEST["modules"])
               for suffix in (["", ".server", ".private"] if i < 16 else [""])]
    commands = [{"label": label, "argv": argv, "cwd": r.CWD, "exit_code": 0, "elapsed_seconds": 1.0,
                 "stdout_sha256": r.sha(audit if label == "fresh-type-and-axiom-audit" else b""),
                 "stderr_sha256": r.sha(b""), "timeout_seconds": timeout, "timed_out": False}
                for label, argv, strict, timeout in r.expected_commands(REQUEST, module)]
    rec = {
        "schema": "e1052-endpoint-minimal-qx4d-lane-v1", "session": r.SESSION,
        "scope": "Original-predicate endpoint applications; not the registered parent",
        "module": module, "required_kernel_modules": r.TARGETS, "status": "passed", "success": True,
        "errors": [], "request_sha256": r.REQUEST_SHA, "request_git_blob": r.REQUEST_BLOB,
        "passed_kernel_modules": [module], "official_stock_verdict": None,
        "complete_two_module_gate": False, "old_native_objects_reused": False,
        "lean_version": "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit " + r.LEAN + ", Release)",
        "bindings_before": bindings, "bindings_after": copy.deepcopy(bindings),
        "sources": sources, "staged_sources_before": staged, "staged_sources_after": copy.deepcopy(staged),
        "objects": objects, "object_archive": {"path": "native-objects.tar.gz", "bytes": 1, "sha256": r.sha(b"x")},
        "commands": commands, "inherited_diagnostics": [], "axioms": axioms,
    }
    return {"receipt": rec, "audit_raw": audit}


def make_log(parsed):
    rec, audit = parsed["receipt"], parsed["audit_raw"]
    raw = (json.dumps(rec, indent=2) + "\n").encode()
    bindings = {"receipt_bytes": len(raw), "receipt_sha256": r.sha(raw),
                "audit_stdout_bytes": len(audit) if audit is not None else None,
                "audit_stdout_sha256": r.sha(audit) if audit is not None else None}
    summary = {"status": rec.get("status"), "module": rec.get("module"),
               "commands": len(rec.get("commands", [])), "objects": len(rec.get("objects", [])),
               "complete_two_module_gate": False}
    lines = [json.dumps(c).encode() for c in rec.get("commands", [])] + [
        json.dumps(summary).encode(), b"QX4D_TEXT_BINDINGS " + json.dumps(bindings).encode(),
        b"QX4D_RECEIPT_JSON_BEGIN", *raw.splitlines(), b"QX4D_RECEIPT_JSON_END"]
    if audit is None:
        lines.append(b"QX4D_TYPE_AXIOM_STDOUT_MISSING")
    else:
        lines += [b"QX4D_TYPE_AXIOM_STDOUT_BEGIN", *audit.splitlines(), b"QX4D_TYPE_AXIOM_STDOUT_END"]
    return b"".join(b"2026-12-14T06:30:00.0000000Z " + line + b"\n" for line in lines)


def metadata():
    run = {"id": r.RUN, "run_attempt": 1, "head_sha": r.ACTIVATION,
           "head_branch": "swarm/problem-Erdos1052.erdos_1052", "repository": {"full_name": r.REPO},
           "path": ".github/workflows/e1052-endpoints-qx4d.yml", "event": "push",
           "status": "completed", "conclusion": "success"}
    steps = ["Require a finalized source manifest", "Authenticate and install the original pinned runtime",
             "Compile all sources, audit eight types, and run one fresh kernel gate",
             "Preserve exact sources, new objects, and real command results"]
    jobs = [{"id": job_id, "run_id": r.RUN, "run_attempt": 1, "head_sha": r.ACTIVATION,
             "name": "verify (" + module + ")", "status": "completed", "conclusion": "success",
             "steps": [{"name": name, "status": "completed", "conclusion": "success"} for name in steps]}
            for module, job_id in r.JOBS.items()]
    artifacts = [{"id": 100 + i, "name": f"e1052-endpoints-qx4d-{module}-{r.RUN}-1",
                  "expired": False, "size_in_bytes": 1, "digest": "sha256:" + r.sha(b"x"),
                  "workflow_run": {"id": r.RUN, "head_sha": r.ACTIVATION}}
                 for i, module in enumerate(r.TARGETS)]
    return run, {"total_count": 2, "jobs": jobs}, {"total_count": 2, "artifacts": artifacts}


class ReconciliationTests(unittest.TestCase):
    def setUp(self):
        self.module = r.TARGETS[0]
        self.parsed = fixture(self.module)

    def rejected(self, change):
        change(self.parsed)
        with self.assertRaises((r.ReconciliationError, KeyError)):
            r.validate_receipt(self.parsed, REQUEST, self.module)

    def test_structural_roundtrip_and_pair(self):
        lanes = {m: r.parse_log(make_log(fixture(m))) for m in r.TARGETS}
        for module, parsed in lanes.items():
            self.assertEqual(r.validate_receipt(parsed, REQUEST, module)["commands"], 26)
        r.validate_pair(lanes)
        self.assertEqual(set(r.validate_metadata(*metadata())), set(r.TARGETS))

    def test_truncated_marker_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(make_log(self.parsed).replace(b"QX4D_RECEIPT_JSON_END", b"TRUNCATED"))

    def test_duplicate_marker_rejected(self):
        raw = make_log(self.parsed)
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(raw + b"2026-12-14T06:30:00Z QX4D_RECEIPT_JSON_END\n")

    def test_missing_printed_command_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(make_log(self.parsed).split(b"\n", 1)[1])

    def test_payload_byte_change_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(make_log(self.parsed).replace(b'"scope": "Original-predicate', b'"scope": "Changed-predicate'))

    def test_missing_timestamp_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(make_log(self.parsed).replace(b"2026-12-14T06:30:00.0000000Z QX4D_RECEIPT_JSON_BEGIN",
                                                        b"QX4D_RECEIPT_JSON_BEGIN"))

    def test_empty_receipt_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.parse_log(make_log({"receipt": {}, "audit_raw": b""}))

    def test_duplicate_json_key_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.strict_json('{"success":false,"success":true}')

    def test_wrong_session_rejected(self):
        self.rejected(lambda p: p["receipt"].update(session="different-session"))

    def test_wrong_source_rejected(self):
        self.rejected(lambda p: p["receipt"]["bindings_before"]["heads"].update(evidence="0" * 40))

    def test_wrong_result_rejected(self):
        self.rejected(lambda p: p["receipt"].update(success=False, status="failed"))

    def test_wrong_module_rejected(self):
        self.rejected(lambda p: p["receipt"].update(module=r.TARGETS[1]))

    def test_missing_command_rejected(self):
        self.rejected(lambda p: p["receipt"]["commands"].pop())

    def test_fresh_option_required(self):
        self.rejected(lambda p: p["receipt"]["commands"][-1]["argv"].remove("--fresh"))

    def test_timeout_with_exit_zero_rejected(self):
        self.rejected(lambda p: p["receipt"]["commands"][-1].update(timed_out=True))

    def test_missing_private_object_rejected(self):
        self.rejected(lambda p: p["receipt"]["objects"].pop(2))

    def test_changed_literal_audit_source_rejected(self):
        self.rejected(lambda p: p["receipt"]["staged_sources_after"][-1].update(sha256="0" * 64))

    def test_unapproved_axiom_rejected(self):
        self.rejected(lambda p: p.update(audit_raw=p["audit_raw"].replace(b"Quot.sound", b"sorryAx")))

    def test_original_predicate_required(self):
        self.rejected(lambda p: p.update(audit_raw=p["audit_raw"].replace(b"IsUnitaryPerfect", b"WeakenedPredicate")))

    def test_cross_lane_object_change_rejected(self):
        lanes = {m: fixture(m) for m in r.TARGETS}
        lanes[r.TARGETS[1]]["receipt"]["objects"][0]["sha256"] = "0" * 64
        with self.assertRaises(r.ReconciliationError):
            r.validate_pair(lanes)

    def test_run_failure_and_wrong_job_rejected(self):
        for change in [lambda run, jobs, artifacts: run.update(conclusion="failure"),
                       lambda run, jobs, artifacts: jobs["jobs"][0].update(id=1),
                       lambda run, jobs, artifacts: run.update(head_sha="0" * 40),
                       lambda run, jobs, artifacts: artifacts["artifacts"][0].update(expired=True)]:
            values = metadata()
            change(*values)
            with self.assertRaises(r.ReconciliationError):
                r.validate_metadata(*values)

    def test_failed_audit_missing_or_empty_is_preserved(self):
        for audit in [None, b"", b"diagnostic without final LF"]:
            parsed = fixture(self.module)
            parsed["receipt"].update(status="failed", success=False, errors=[{"message": "synthetic failure"}])
            parsed["audit_raw"] = audit
            recovered = r.parse_log(make_log(parsed))
            self.assertEqual(recovered["audit_raw"], audit)
            self.assertEqual(recovered["receipt"]["status"], "failed")
            with self.assertRaises(r.ReconciliationError):
                r.validate_receipt(recovered, REQUEST, self.module)

    def test_request_byte_change_rejected(self):
        with self.assertRaises(r.ReconciliationError):
            r.read_request(REQUEST_RAW + b" ")

    def test_native_tar_bodies_checked(self):
        expected = r.indexed(self.parsed["receipt"]["objects"], "path")
        def archive_bytes(corrupt=False, missing=False, duplicate=False):
            output = io.BytesIO()
            with tarfile.open(fileobj=output, mode="w:gz") as archive:
                names = list(expected)[:-1] if missing else list(expected)
                if duplicate:
                    names.append(names[0])
                for i, name in enumerate(names):
                    raw = b"y" if corrupt and i == 0 else b"x"
                    item = tarfile.TarInfo(name)
                    item.size = len(raw)
                    archive.addfile(item, io.BytesIO(raw))
            return io.BytesIO(output.getvalue())
        self.assertEqual(len(r.verify_native_archive(archive_bytes(), expected)), 54)
        for kwargs in [{"corrupt": True}, {"missing": True}, {"duplicate": True}]:
            with self.assertRaises(r.ReconciliationError):
                r.verify_native_archive(archive_bytes(**kwargs), expected)


if __name__ == "__main__":
    unittest.main()
