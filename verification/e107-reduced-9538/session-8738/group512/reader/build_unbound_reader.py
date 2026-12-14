#!/usr/bin/env python3
"""Adapt the reviewed four-leaf reader without binding imaginary run evidence."""
import ast
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
SOURCE_COMMIT = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
SOURCE_PATH = "verification/e107-reduced-9538/session-8738/group256/reader/audit_artifact.py"
SOURCE_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def main():
    original = subprocess.check_output(["git", "-C", str(REPO), "show", SOURCE_COMMIT + ":" + SOURCE_PATH])
    assert identity(original)["sha256"] == SOURCE_SHA
    text = original.decode()
    changes = []
    substitutions = [
        ("Group256", "Group512"), ("group256", "group512"),
        ("leaf06", "leaf19"), ("leaf07", "leaf20"), ("leaf08", "leaf21"), ("leaf09", "leaf22"),
        ("wrapper06", "wrapper19"), ("wrapper07", "wrapper20"), ("wrapper08", "wrapper21"), ("wrapper09", "wrapper22"),
        ("[4, 4, 4, 0, 0, 0, 0]", "[4, 3, 4, 0, 0, 0, 0]"),
        ("cases256 through365", "cases512 through656"),
    ]
    for before, after in substitutions:
        assert before in text and after not in text
        positions = []
        start = 0
        while (position := text.find(before, start)) >= 0:
            positions.append(position)
            start = position + len(before)
        changes.append({"before": before, "after": after, "positions_before_this_edit": positions})
        text = text.replace(before, after)
    inverse = text
    for edit in reversed(changes):
        assert inverse.count(edit["after"]) == len(edit["positions_before_this_edit"])
        inverse = inverse.replace(edit["after"], edit["before"])
    assert inverse.encode() == original
    old_ast, new_ast = ast.parse(original), ast.parse(text)
    old_funcs = {n.name: ast.get_source_segment(original.decode(), n) for n in old_ast.body if isinstance(n, ast.FunctionDef)}
    new_funcs = {n.name: ast.get_source_segment(text, n) for n in new_ast.body if isinstance(n, ast.FunctionDef)}
    assert old_funcs.keys() == new_funcs.keys()
    unchanged = [n for n in old_funcs if old_funcs[n] == new_funcs[n]]
    assert set(old_funcs) - set(unchanged) == {"expected_audit", "main"}
    assert old_funcs["expected_audit"].replace("Group256", "Group512") == new_funcs["expected_audit"]
    def need_calls(tree):
        return sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "need" for n in ast.walk(tree))
    assert need_calls(old_ast) == need_calls(new_ast) == 117
    for name in ("RUN", "ATTEMPT", "WORKFLOW", "JOB"):
        assert name + " = 0\n" in text
    assert 'HEAD = "' + "0" * 40 + '"' in text
    assert text.count('": "' + "0" * 64 + '"') == 4
    (HERE / "baseline-group256-audit_artifact.py").write_bytes(original)
    (HERE / "audit_artifact.py").write_text(text)
    patch = "".join(difflib.unified_diff(original.decode().splitlines(True), text.splitlines(True),
                                          fromfile="reviewed-group256-unbound-reader", tofile="group512-unbound-reader"))
    (HERE / "adaptation.patch").write_text(patch)
    report = {
        "status": "UNBOUND_STATIC_ADAPTATION_PENDING_INDEPENDENT_REVIEW_AND_ACTUAL_RUN",
        "session_id": "sess-20261214-0409-8738", "claim_commit": SOURCE_COMMIT,
        "source_path": SOURCE_PATH, "source_reader": identity(original),
        "adapted_reader": identity(text.encode()), "exact_inverse": True,
        "literal_substitution_families": changes, "unchanged_top_level_helpers": unchanged,
        "only_non_main_helper_change": "expected_audit documentation label Group256 to Group512",
        "acceptance_predicates_retained": need_calls(new_ast),
        "inventories": {"stock": 7, "sources": 12, "strict_compiler_kernel_pairs": 17,
                        "types": 21, "axiom_reports": 37, "messages": 74, "commands": 41,
                        "trusted_files": 109, "hypothesis_counts": [4, 3, 4, 0, 0, 0, 0]},
        "unbound_guard_retained": True, "actual_ids_or_source_pins_invented": False,
        "reader_main_executed": False, "group512_closed": False, "all_990_proved": False,
        "builder": identity(Path(__file__).read_bytes())
    }
    (HERE / "adaptation-review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "reader": report["adapted_reader"],
                      "acceptance_predicates_retained": report["acceptance_predicates_retained"],
                      "substitution_families": len(changes)}, indent=2))


if __name__ == "__main__":
    main()
