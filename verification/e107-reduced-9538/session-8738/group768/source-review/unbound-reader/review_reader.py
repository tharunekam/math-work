#!/usr/bin/env python3
"""Review the three-leaf Group768 reader adaptation; never invoke reader main."""
from pathlib import Path
import ast
import datetime
import difflib
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
READER = GROUP / "reader"
CLAIM = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
BASE_COMMIT = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
BASE_PATH = "verification/e107-reduced-9538/session-8738/group256/reader/audit_artifact.py"
BASE_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"
READER_SHA = "04fd476782d14e28bbb254d6c2a18d9797943d17d18b5fdd01591781fbcc4111"
SUBSTITUTIONS = [
    ("Group256", "Group768"), ("group256", "group768"),
    (', "leaf09"', ''), (', "wrapper09"', ''),
    ("leaf06", "leaf30"), ("leaf07", "leaf31"), ("leaf08", "leaf32"), ("leaf09", "leaf32"),
    ("wrapper06", "wrapper30"), ("wrapper07", "wrapper31"), ("wrapper08", "wrapper32"),
    ('["step"] * 4', '["step"] * 3'),
    ("[4, 4, 4, 0, 0, 0, 0]", "[4, 2, 3, 0, 0, 0]"),
    ("validation_sources[:4]", "validation_sources[:3]"),
    ("validation_sources[4]", "validation_sources[3]"),
    ("== 12", "== 10"),
    ('len(commands) == 41 and len({c["label"] for c in commands}) == 41',
     'len(commands) == 34 and len({c["label"] for c in commands}) == 34'),
    ("expected_names = 8 if index < 4 else 5", "expected_names = 8 if index < 3 else 4"),
    ("expected_examples = 4 if index < 4 else 5", "expected_examples = 4 if index < 3 else 4"),
    ("== 17", "== 14"), ("== 21", "== 16"), ("== 37", "== 28"),
    ("audit_message_count == 74", "audit_message_count == 56"),
    ("seven genuine stock stages", "six genuine stock stages"),
    ("cases256 through365", "cases768 through882"),
    ("stock_stages=7, strict_compiler_passes=17, independent_kernel_passes=17",
     "stock_stages=6, strict_compiler_passes=14, independent_kernel_passes=14"),
    ("exact_type_checks=21", "exact_type_checks=16")]


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    baseline = (READER / "baseline-group256-audit_artifact.py").read_bytes()
    raw = (READER / "audit_artifact.py").read_bytes()
    assert identity(baseline)["sha256"] == BASE_SHA
    assert identity(raw)["sha256"] == READER_SHA
    assert baseline == subprocess.check_output(["git", "-C", str(REPO), "show", BASE_COMMIT + ":" + BASE_PATH])
    prior_review = REPO / "verification/e107-reduced-9538/session-8738/group256/gate-review/unbound-reader/review.json"
    assert identity(prior_review.read_bytes())["sha256"] == "7f93ab3974efd6c5a3949e14167a3790fc5b54f1f00495da015c92db58172de1"
    adaptation_raw = (READER / "adaptation-review.json").read_bytes()
    adaptation = json.loads(adaptation_raw)
    assert adaptation["claim_commit"] == CLAIM and adaptation["source_commit"] == BASE_COMMIT
    assert adaptation["source_path"] == BASE_PATH
    assert adaptation["source_reader"] == identity(baseline) and adaptation["adapted_reader"] == identity(raw)
    assert adaptation["builder"] == identity((READER / "build_unbound_reader.py").read_bytes())
    edits = adaptation["literal_substitution_families"]
    assert len(edits) == len(SUBSTITUTIONS) == 27
    text, actual_edits = baseline.decode(), []
    for (before, after), edit in zip(SUBSTITUTIONS, edits):
        assert edit["before"] == before and edit["after"] == after
        positions = [m.start() for m in re.finditer(re.escape(before), text)]
        assert len(positions) == edit["occurrences"] > 0
        assert positions == edit["positions_before_this_edit"]
        after_positions = [pos + index * (len(after) - len(before)) for index, pos in enumerate(positions)]
        assert after_positions == edit["positions_after_this_edit"]
        actual_edits.append((before, after, after_positions))
        text = text.replace(before, after)
    assert text.encode() == raw
    inverse = text
    for before, after, positions in reversed(actual_edits):
        for pos in reversed(positions):
            assert inverse[pos:pos + len(after)] == after
            inverse = inverse[:pos] + before + inverse[pos + len(after):]
    assert inverse.encode() == baseline
    expected_patch = "".join(difflib.unified_diff(baseline.decode().splitlines(True), text.splitlines(True),
                                                 fromfile="reviewed-group256-unbound-reader", tofile="group768-unbound-reader"))
    assert (READER / "adaptation.patch").read_text() == expected_patch
    old_ast, new_ast = ast.parse(baseline), ast.parse(raw)
    def helpers(tree, source):
        return {n.name: ast.get_source_segment(source, n) for n in ast.walk(tree)
                if isinstance(n, ast.FunctionDef) and n.name not in ("main", "expected_audit")}
    old_helpers, new_helpers = helpers(old_ast, baseline.decode()), helpers(new_ast, text)
    assert old_helpers == new_helpers and len(new_helpers) == 11
    expected_helper_names = ["need", "digest", "fp_bytes", "pin_of", "save", "main.raw", "main.read_json",
                             "main.fingerprint", "main.check_command", "main.object_set", "main.stock_module"]
    assert adaptation["unchanged_helpers"] == expected_helper_names
    old_audit = next(n for n in old_ast.body if isinstance(n, ast.FunctionDef) and n.name == "expected_audit")
    new_audit = next(n for n in new_ast.body if isinstance(n, ast.FunctionDef) and n.name == "expected_audit")
    assert ast.get_source_segment(baseline.decode(), old_audit).replace("Group256", "Group768") == ast.get_source_segment(text, new_audit)
    def predicates(tree):
        return [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name) and n.func.id == "need"]
    assert len(predicates(old_ast)) == len(predicates(new_ast)) == adaptation["acceptance_predicates_retained"] == 117
    constants = {}
    for node in new_ast.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                constants[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    assert all(constants[key] == 0 for key in ("RUN", "ATTEMPT", "WORKFLOW", "JOB"))
    assert constants["HEAD"] == "0" * 40
    assert constants["PINS"] == {name: "0" * 64 for name in
                                ("source-check.py", "source-request.json", "source-workflow.yml", "formal-lakefile.toml")}
    assert constants["ALLOWED"] == {"propext", "Classical.choice", "Quot.sound"}
    assert constants["STRICT_FLAGS"] == ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true",
                                        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
    main_node = next(n for n in new_ast.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    first_try = next(n for n in main_node.body if isinstance(n, ast.Try))
    guard = first_try.body[0]
    assert isinstance(guard, ast.Expr) and isinstance(guard.value, ast.Call)
    assert isinstance(guard.value.func, ast.Name) and guard.value.func.id == "need"
    assert "UNBOUND_READER" in ast.literal_eval(guard.value.args[1])
    assert isinstance(first_try.body[1], ast.Assign) and first_try.body[1].targets[0].id == "metadata"
    assert eval(compile(ast.Expression(guard.value.args[0]), "pure_unbound_guard_only", "eval"), dict(constants, re=re)) is False
    inventory = {"stock": 6, "sources": 10, "strict_compiler_kernel_pairs": 14,
                 "types": 16, "axiom_reports": 28, "messages": 56, "commands": 34,
                 "trusted_files": 109, "hypothesis_counts": [4, 2, 3, 0, 0, 0]}
    assert adaptation["inventories"] == inventory
    assert adaptation["original_leaf_ids"] == ["leaf30", "leaf31", "leaf32"]
    assert adaptation["canonical_seed_leaf"] == "leaf32" and adaptation["exact_group_interval"] == [768, 883]
    assert adaptation["parent_quadrant_read_only_owner"] == "sess-20261214-0409-8f15"
    for key in ("reader_main_executed", "actual_ids_or_source_pins_invented", "group768_closed", "all_990_proved"):
        assert adaptation[key] is False
    report = {
        "status": "UNBOUND_READER_STATIC_LOGIC_REVIEW_PASS_ACTUAL_BINDING_REQUIRED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "baseline_source_commit": BASE_COMMIT, "baseline_source_path": BASE_PATH,
        "baseline": identity(baseline), "reader": identity(raw), "adaptation_report": identity(adaptation_raw),
        "patch": identity((READER / "adaptation.patch").read_bytes()), "review_script": identity(Path(__file__).read_bytes()),
        "literal_substitution_families": 27, "literal_occurrences": sum(len(x[2]) for x in actual_edits),
        "exact_forward_and_position_based_inverse": True, "overlapping_leaf_names_and_empty_deletions_reversed_by_recorded_positions": True,
        "byte_identical_helpers": expected_helper_names, "expected_audit_only_documentation_label_changed": True,
        "all_acceptance_predicates_retained": 117, "expected_inventory": inventory,
        "unbound_guard_precedes_evidence_reads_and_evaluates_false": True,
        "unbound_identity": {key: constants[key] for key in ("RUN", "ATTEMPT", "HEAD", "WORKFLOW", "JOB", "PINS")},
        "scope": {"unconditional_group": [768, 883], "fourth_quadrant_premises": 2,
                  "other_quadrant_premises_not_discharged": [[883, 990]], "peer_quadrant_owner": "sess-20261214-0409-8f15"},
        "preserved_controls": ["Direct run/attempt/head/workflow/job and original ZIP provenance",
                               "All bounded archive member paths, sizes and checksums",
                               "Immutable independent control files, runtime, source bytes and module object identities",
                               "Unchanged stock lint and elaboration commands, nonce guards and standard axiom allowlist",
                               "Strict compiler flags, clean diagnostics and fresh independent kernel replay",
                               "Exact sibling ancestry, three wrapper types and unconditional group conclusion",
                               "16 literal types, 28 named axiom reports, 56 positioned messages and 34 ordered command receipts"],
        "reader_main_executed": False, "artifact_authenticated": False, "Lean_executed": False,
        "actual_run_binding_complete": False, "group768_proved": False,
        "root_problem_proved": False, "publication_performed": False,
        "remaining_review": "Review the final Group768 gate and four literal audit contracts; then bind actual run identities and immutable control hashes in a separate reader before artifact authentication."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **identity(target.read_bytes())}))


if __name__ == "__main__":
    main()
