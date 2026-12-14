#!/usr/bin/env python3
"""Reversibly adapt the reviewed reader to the exact three-leaf Group768 scope."""
import ast
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
CLAIM_COMMIT = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
SOURCE_COMMIT = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
SOURCE_PATH = "verification/e107-reduced-9538/session-8738/group256/reader/audit_artifact.py"
SOURCE_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def functions(source):
    result = {}
    def visit(node, parents=()):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            parents = parents + (node.name,)
            result[".".join(parents)] = ast.get_source_segment(source, node)
        for child in ast.iter_child_nodes(node):
            visit(child, parents)
    visit(ast.parse(source))
    return result


def main():
    original = subprocess.check_output(["git", "-C", str(REPO), "show", SOURCE_COMMIT + ":" + SOURCE_PATH])
    assert identity(original)["sha256"] == SOURCE_SHA
    text = original.decode()
    changes = []
    substitutions = [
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
        ("exact_type_checks=21", "exact_type_checks=16"),
    ]
    for before, after in substitutions:
        assert before and before in text
        positions = []
        start = 0
        while (position := text.find(before, start)) >= 0:
            positions.append(position)
            start = position + len(before)
        after_positions = [p + i * (len(after) - len(before)) for i, p in enumerate(positions)]
        changes.append({"before": before, "after": after, "occurrences": len(positions),
                        "positions_before_this_edit": positions,
                        "positions_after_this_edit": after_positions})
        text = text.replace(before, after)
    inverse = text
    for edit in reversed(changes):
        for position in reversed(edit["positions_after_this_edit"]):
            assert inverse[position:position + len(edit["after"])] == edit["after"]
            inverse = inverse[:position] + edit["before"] + inverse[position + len(edit["after"]):]
    assert inverse.encode() == original
    old_functions, new_functions = functions(original.decode()), functions(text)
    assert old_functions.keys() == new_functions.keys()
    unchanged = [name for name in old_functions if old_functions[name] == new_functions[name]]
    assert set(old_functions) - set(unchanged) == {"expected_audit", "main"}
    assert len(unchanged) == 11
    assert old_functions["expected_audit"].replace("Group256", "Group768") == new_functions["expected_audit"]
    def need_calls(source):
        return sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "need"
                   for n in ast.walk(ast.parse(source)))
    assert need_calls(original) == need_calls(text) == 117
    for name in ("RUN", "ATTEMPT", "WORKFLOW", "JOB"):
        assert name + " = 0\n" in text
    assert 'HEAD = "' + "0" * 40 + '"' in text
    assert text.count('\": \"' + "0" * 64 + '\"') == 4
    guard = '"UNBOUND_READER: actual run/attempt/head/workflow/job and final independently reviewed source pins are required"'
    assert text.index(guard) < text.index('metadata = {}')
    (HERE / "baseline-group256-audit_artifact.py").write_bytes(original)
    (HERE / "audit_artifact.py").write_text(text)
    patch = "".join(difflib.unified_diff(original.decode().splitlines(True), text.splitlines(True),
                                        fromfile="reviewed-group256-unbound-reader", tofile="group768-unbound-reader"))
    (HERE / "adaptation.patch").write_text(patch)
    report = {
        "status": "UNBOUND_STATIC_ADAPTATION_PENDING_INDEPENDENT_REVIEW_AND_ACTUAL_RUN",
        "session_id": "sess-20261214-0409-8738", "claim_commit": CLAIM_COMMIT,
        "source_commit": SOURCE_COMMIT, "source_path": SOURCE_PATH, "source_reader": identity(original),
        "adapted_reader": identity(text.encode()), "exact_inverse": True,
        "literal_substitution_families": changes, "unchanged_helpers": unchanged,
        "only_non_main_helper_change": "expected_audit documentation label Group256 to Group768",
        "acceptance_predicates_retained": need_calls(text),
        "inventories": {"stock": 6, "sources": 10, "strict_compiler_kernel_pairs": 14,
                        "types": 16, "axiom_reports": 28, "messages": 56, "commands": 34,
                        "trusted_files": 109, "hypothesis_counts": [4, 2, 3, 0, 0, 0]},
        "original_leaf_ids": ["leaf30", "leaf31", "leaf32"], "canonical_seed_leaf": "leaf32",
        "exact_group_interval": [768, 883], "parent_quadrant_read_only_owner": "sess-20261214-0409-8f15",
        "unbound_guard_retained": True, "actual_ids_or_source_pins_invented": False,
        "reader_main_executed": False, "group768_closed": False, "all_990_proved": False,
        "builder": identity(Path(__file__).read_bytes())
    }
    (HERE / "adaptation-review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "reader": report["adapted_reader"],
                      "acceptance_predicates_retained": report["acceptance_predicates_retained"],
                      "substitution_families": len(changes), "unchanged_helpers": len(unchanged)}, indent=2))


if __name__ == "__main__":
    main()
