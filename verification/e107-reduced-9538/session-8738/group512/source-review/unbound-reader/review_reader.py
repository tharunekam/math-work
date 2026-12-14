#!/usr/bin/env python3
"""Review the finite Group512 reader adaptation without executing its main."""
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
CLAIM = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
BASE_PATH = "verification/e107-reduced-9538/session-8738/group256/reader/audit_artifact.py"
BASE_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"
READER_SHA = "20c8a9ee57803e03965fe0fc550b44a43cdaa07872f53bf9350ccfc9225931a9"
SUBSTITUTIONS = [
    ("Group256", "Group512"), ("group256", "group512"),
    ("leaf06", "leaf19"), ("leaf07", "leaf20"), ("leaf08", "leaf21"), ("leaf09", "leaf22"),
    ("wrapper06", "wrapper19"), ("wrapper07", "wrapper20"), ("wrapper08", "wrapper21"), ("wrapper09", "wrapper22"),
    ("[4, 4, 4, 0, 0, 0, 0]", "[4, 3, 4, 0, 0, 0, 0]"),
    ("cases256 through365", "cases512 through656")]


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    baseline = (READER / "baseline-group256-audit_artifact.py").read_bytes()
    raw = (READER / "audit_artifact.py").read_bytes()
    assert identity(baseline)["sha256"] == BASE_SHA
    assert identity(raw)["sha256"] == READER_SHA
    original = subprocess.check_output(["git", "-C", str(REPO), "show", CLAIM + ":" + BASE_PATH])
    assert original == baseline
    prior_review = REPO / "verification/e107-reduced-9538/session-8738/group256/gate-review/unbound-reader/review.json"
    assert identity(prior_review.read_bytes())["sha256"] == "7f93ab3974efd6c5a3949e14167a3790fc5b54f1f00495da015c92db58172de1"
    adaptation_raw = (READER / "adaptation-review.json").read_bytes()
    adaptation = json.loads(adaptation_raw)
    assert adaptation["claim_commit"] == CLAIM and adaptation["source_path"] == BASE_PATH
    assert adaptation["source_reader"] == identity(baseline)
    assert adaptation["adapted_reader"] == identity(raw)
    assert adaptation["builder"] == identity((READER / "build_unbound_reader.py").read_bytes())
    edits = adaptation["literal_substitution_families"]
    assert len(edits) == len(SUBSTITUTIONS) == 12
    text = baseline.decode()
    forward_edits = []
    for (before, after), edit in zip(SUBSTITUTIONS, edits):
        assert edit["before"] == before and edit["after"] == after
        assert before in text and after not in text
        positions = [m.start() for m in re.finditer(re.escape(before), text)]
        assert edit["positions_before_this_edit"] == positions
        after_positions = [pos + index * (len(after) - len(before)) for index, pos in enumerate(positions)]
        forward_edits.append((before, after, after_positions))
        text = text.replace(before, after)
    assert text.encode() == raw
    inverse = text
    for before, after, positions in reversed(forward_edits):
        for pos in reversed(positions):
            assert inverse[pos:pos + len(after)] == after
            inverse = inverse[:pos] + before + inverse[pos + len(after):]
    assert inverse.encode() == baseline
    expected_patch = "".join(difflib.unified_diff(baseline.decode().splitlines(True), text.splitlines(True),
                                                 fromfile="reviewed-group256-unbound-reader", tofile="group512-unbound-reader"))
    assert (READER / "adaptation.patch").read_text() == expected_patch
    old_ast, new_ast = ast.parse(baseline), ast.parse(raw)
    def helpers(tree, source):
        return {n.name: ast.get_source_segment(source, n) for n in tree.body if isinstance(n, ast.FunctionDef)}
    old_helpers, new_helpers = helpers(old_ast, baseline.decode()), helpers(new_ast, text)
    assert old_helpers.keys() == new_helpers.keys()
    unchanged = [name for name in old_helpers if old_helpers[name] == new_helpers[name]]
    assert len(unchanged) == 5 and set(old_helpers) - set(unchanged) == {"expected_audit", "main"}
    assert adaptation["unchanged_top_level_helpers"] == unchanged
    def all_helpers(tree, source):
        return {n.name: ast.get_source_segment(source, n) for n in ast.walk(tree)
                if isinstance(n, ast.FunctionDef) and n.name not in ("main", "expected_audit")}
    old_all, new_all = all_helpers(old_ast, baseline.decode()), all_helpers(new_ast, text)
    assert old_all == new_all and len(new_all) == 11
    assert old_helpers["expected_audit"].replace("Group256", "Group512") == new_helpers["expected_audit"]
    def predicates(tree):
        return [n for n in ast.walk(tree) if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name) and n.func.id == "need"]
    assert len(predicates(old_ast)) == len(predicates(new_ast)) == 117
    assert adaptation["acceptance_predicates_retained"] == 117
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
    # Only this pure Boolean expression is evaluated; main and all evidence readers remain uncalled.
    assert eval(compile(ast.Expression(guard.value.args[0]), "pure_unbound_guard_only", "eval"), dict(constants, re=re)) is False
    expected_inventory = {"stock": 7, "sources": 12, "strict_compiler_kernel_pairs": 17,
                          "types": 21, "axiom_reports": 37, "messages": 74, "commands": 41,
                          "trusted_files": 109, "hypothesis_counts": [4, 3, 4, 0, 0, 0, 0]}
    assert adaptation["inventories"] == expected_inventory
    assert adaptation["reader_main_executed"] is adaptation["group512_closed"] is adaptation["all_990_proved"] is False
    assert adaptation["actual_ids_or_source_pins_invented"] is False
    report = {
        "status": "UNBOUND_READER_STATIC_LOGIC_REVIEW_PASS_ACTUAL_BINDING_REQUIRED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "baseline_source_path": BASE_PATH,
        "baseline": identity(baseline), "reader": identity(raw),
        "adaptation_report": identity(adaptation_raw), "patch": identity((READER / "adaptation.patch").read_bytes()),
        "review_script": identity(Path(__file__).read_bytes()),
        "literal_substitution_families": 12, "literal_occurrences": sum(len(x[2]) for x in forward_edits),
        "exact_forward_and_position_based_inverse": True,
        "byte_identical_helpers": list(new_all), "byte_identical_top_level_helpers": unchanged,
        "expected_audit_only_documentation_label_changed": True,
        "all_acceptance_predicates_retained": 117, "expected_inventory": expected_inventory,
        "unbound_guard_precedes_evidence_reads_and_evaluates_false": True,
        "unbound_identity": {key: constants[key] for key in ("RUN", "ATTEMPT", "HEAD", "WORKFLOW", "JOB", "PINS")},
        "scope": {"unconditional_group": [512, 657], "third_quadrant_premises": 3,
                  "other_quadrant_premises_not_discharged": [[657, 716], [716, 768]]},
        "preserved_controls": ["Direct run/attempt/head/workflow/job and original ZIP provenance",
                               "All bounded archive member paths, sizes and checksums",
                               "Immutable independent control files, runtime, source bytes and module object identities",
                               "Unchanged stock lint and elaboration commands, nonce guards and standard axiom allowlist",
                               "Strict compiler flags, clean diagnostics and fresh independent kernel replay",
                               "Exact sibling ancestry, wrapper type contracts and unconditional group conclusion",
                               "21 literal types, 37 named axiom reports, 74 positioned messages and 41 ordered command receipts"],
        "reader_main_executed": False, "artifact_authenticated": False, "Lean_executed": False,
        "actual_run_binding_complete": False, "group512_proved": False,
        "root_problem_proved": False, "publication_performed": False,
        "remaining_review": "Review final Group512 gate and exact literal audit contracts; then bind only real run identities and immutable control hashes in a separate reader copy before artifact authentication."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **identity(target.read_bytes())}))


if __name__ == "__main__":
    main()
