#!/usr/bin/env python3
"""Independently review the unbound reader logic; never invoke artifact main."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
READER = GROUP / "reader"
READER_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"
BASE_SHA = "729c6849c487bd4a56e680c05ab91977d9df4068e863dbde0ec77aa49351dabc"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def funcs(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, ast.FunctionDef) and n.name not in ("main", "expected_audit")}


def main():
    baseline_raw = (READER / "baseline-group366-audit_artifact.py").read_bytes()
    reader_raw = (READER / "audit_artifact.py").read_bytes()
    assert identity(baseline_raw)["sha256"] == BASE_SHA
    assert identity(reader_raw)["sha256"] == READER_SHA
    package_raw = (READER / "package-manifest.json").read_bytes()
    package = json.loads(package_raw)
    assert len(package["manifest"]) == 11
    for row in package["manifest"]:
        actual = identity((READER / row["path"]).read_bytes())
        assert actual["bytes"] == row["bytes"] and actual["sha256"] == row["sha256"]
    adaptation_raw = (READER / "adaptation-report.json").read_bytes()
    adaptation = json.loads(adaptation_raw)
    assert identity(adaptation_raw)["sha256"] == "05a118c6dd71a500743b8d7e04d5d1032f30955ad9bef9da78c5d39b653b2715"
    edits = adaptation["reversible_edits"]
    assert len(edits) == 32
    original, actual = baseline_raw.decode(), reader_raw.decode()
    transformed = original
    for edit in edits:
        assert transformed.count(edit["before"]) == edit["count"]
        positions = [match.start() for match in re.finditer(re.escape(edit["before"]), transformed)]
        assert positions == edit["character_offsets_before_edit"]
        assert [position + index * (len(edit["after"]) - len(edit["before"]))
                for index, position in enumerate(positions)] == edit["character_offsets_after_edit"]
        transformed = transformed.replace(edit["before"], edit["after"])
    assert transformed == actual
    recovered = actual
    for edit in reversed(edits):
        for position in reversed(edit["character_offsets_after_edit"]):
            assert recovered[position:position + len(edit["after"])] == edit["after"]
            recovered = recovered[:position] + edit["before"] + recovered[position + len(edit["after"]):]
    assert recovered == original
    old_helpers, new_helpers = funcs(original), funcs(actual)
    assert old_helpers == new_helpers and len(new_helpers) == 11
    original_ast, actual_ast = ast.parse(original), ast.parse(actual)
    old_render = next(n for n in original_ast.body if isinstance(n, ast.FunctionDef) and n.name == "expected_audit")
    new_render = next(n for n in actual_ast.body if isinstance(n, ast.FunctionDef) and n.name == "expected_audit")
    assert ast.get_source_segment(actual, new_render) == ast.get_source_segment(original, old_render).replace("Group366", "Group256")
    def need_calls(tree):
        return [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name) and n.func.id == "need"]
    assert len(need_calls(original_ast)) == 116 and len(need_calls(actual_ast)) == 117

    values = {}
    for node in actual_ast.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                values[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    for name in ("RUN", "ATTEMPT", "WORKFLOW", "JOB"):
        assert values[name] == 0
    assert values["HEAD"] == "0" * 40
    assert values["PINS"] == {name: "0" * 64 for name in
                              ("source-check.py", "source-request.json", "source-workflow.yml", "formal-lakefile.toml")}
    assert values["ALLOWED"] == {"propext", "Classical.choice", "Quot.sound"}
    expected_flags = ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true",
                      "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
    assert values["STRICT_FLAGS"] == expected_flags
    main_node = next(n for n in actual_ast.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    first_try = next(n for n in main_node.body if isinstance(n, ast.Try))
    guard = first_try.body[0]
    assert isinstance(guard, ast.Expr) and isinstance(guard.value, ast.Call)
    assert isinstance(guard.value.func, ast.Name) and guard.value.func.id == "need"
    assert "UNBOUND_READER" in ast.literal_eval(guard.value.args[1])
    assert isinstance(first_try.body[1], ast.Assign) and first_try.body[1].targets[0].id == "metadata"
    # Evaluate just the new pure guard expression, without opening metadata, ZIP or controls.
    guard_env = dict(values, re=re)
    assert eval(compile(ast.Expression(guard.value.args[0]), "unbound_guard_only", "eval"), guard_env) is False
    assert not any(isinstance(n, (ast.Import, ast.ImportFrom)) and
                   (getattr(n, "module", "") == "subprocess" or any(a.name == "subprocess" for a in getattr(n, "names", [])))
                   for n in actual_ast.body)

    request_raw = (GROUP / "gate/request.json").read_bytes()
    assert hashlib.sha256(request_raw).hexdigest() == "2a71852df24b3664fff4ded30761496578770e46a4ec32bdedd23e90fe1dc874"
    request = json.loads(request_raw)
    rendered = []
    for audit in request["audits"]:
        lines = ["import " + name for name in audit["imports"]]
        lines += ["", "/-! Exact Group256 " + audit["id"] + " public type and axiom contracts. -/", ""]
        lines += ["example : " + item["type"] + " := " + item["term"] for item in audit["examples"]]
        lines += [""]
        for name in audit["axiom_names"]:
            lines += ["#check " + name, "#print axioms " + name]
        raw = ("\n".join(lines) + "\n").encode()
        path = READER / "draft-contract-previews" / (audit["module"] + ".lean")
        assert path.read_bytes() == raw
        row = next(r for r in adaptation["draft_generated_contracts"] if r["id"] == audit["id"])
        assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        rendered.append({"id": audit["id"], "module": audit["module"], **identity(raw),
                         "literal_examples": len(audit["examples"]), "named_reports": len(audit["axiom_names"])})
    assert len(rendered) == 5
    assert sum(r["literal_examples"] for r in rendered) == 21
    assert sum(r["named_reports"] for r in rendered) == 37
    assert adaptation["expected_inventory"] == {
        "axiom_reports": 37, "exact_types": 21, "native_modules": 17,
        "positioned_messages": 74, "sources": 12, "stock_stages": 7,
        "trusted_inputs": 109, "wrapped_commands": 41}
    for key in ("actual_identity_bound", "final_source_pins_bound", "artifact_reader_executed",
                "new_lean_execution", "group256_closed", "all_990_proved", "publication_performed"):
        assert adaptation[key] is False

    report = {
        "status": "UNBOUND_READER_STATIC_LOGIC_REVIEW_PASS_ACTUAL_BINDING_REQUIRED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "reader": identity(reader_raw), "baseline": identity(baseline_raw),
        "package_manifest": identity(package_raw), "adaptation_report": identity(adaptation_raw),
        "review_script": identity(Path(__file__).read_bytes()),
        "package_files_authenticated": 11, "reversible_edits": 32,
        "byte_identical_helpers": sorted(new_helpers),
        "expected_audit_only_label_changed": True,
        "inherited_acceptance_predicates": 116, "added_unbound_guard_predicates": 1,
        "unbound_guard_precedes_external_evidence_reads_and_evaluates_false": True,
        "unbound_identity": {key: values[key] for key in ("RUN", "ATTEMPT", "HEAD", "WORKFLOW", "JOB", "PINS")},
        "expected_inventory": adaptation["expected_inventory"],
        "independently_rendered_draft_contracts": rendered,
        "preserved_acceptance_controls": [
            "Actual GitHub run/attempt/head/branch/workflow/job and original ZIP digest/size binding",
            "Complete archive member checksums with bounded paths, sizes and no symlinks",
            "Final independent control hashes and candidate/trusted-input byte identities",
            "Exact immutable runtime/Mathlib/toolchain hashes and source/object sidecars",
            "Unchanged stock command, lint/guard nonce and standard-only recursive axioms",
            "Strict compiler flags, clean diagnostics and fresh independent kernel replay",
            "Original sibling ancestry, unique namespace wrappers and unconditional closure target",
            "Exactly 21 literal types, 37 ordered named reports and 74 exact source-positioned messages",
            "41 ordered zero-exit command receipts and authenticated stdout/stderr/resource streams",
            "Incomplete verification retains failure evidence without claiming acceptance"],
        "reader_main_executed": False, "artifact_or_external_metadata_read_by_reader": False,
        "Lean_executed": False, "CI_executed": False, "actual_run_binding_complete": False,
        "group256_proved": False, "root_problem_proved": False, "publication_performed": False,
        "next_required_step": "After the actual activation/run exists, bind its real identities and independently reviewed final control hashes in a separate reviewed reader copy. Then authenticate the original artifact and direct API metadata; unbound logic alone proves no result."}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
