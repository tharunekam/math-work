"""Reproduce the UNBOUND Group256 reader from the frozen Group366 reader.

This records reversible, occurrence-bounded edits. It never runs the artifact
reader, activates a gate, executes Lean, or accepts a theorem. Runtime identity
binding and final source pins require a later separately reviewed change.
"""
import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path


BASELINE_SHA256 = "729c6849c487bd4a56e680c05ab91977d9df4068e863dbde0ec77aa49351dabc"
SOURCE_COMMIT = "b5012b2d734fa405d1414527f566b47cf9d79d0d"
SESSION = "sess-20261214-0409-8738"
IDENTICAL_HELPERS = (
    "need", "digest", "fp_bytes", "pin_of", "save", "raw", "read_json",
    "fingerprint", "check_command", "object_set", "stock_module",
)


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def functions(text):
    tree = ast.parse(text)
    result = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            assert node.name not in result, node.name
            result[node.name] = ast.get_source_segment(text, node)
    return result


def render_function(text):
    parsed = ast.parse(text)
    node = next(n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == "expected_audit")
    scope = {}
    exec(compile(ast.Module(body=[node], type_ignores=[]), "<reviewed-expectation-renderer>", "exec"), scope)
    return scope["expected_audit"]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--request", type=Path, default=Path(__file__).resolve().parent.parent / "gate/request.json")
    args = cli.parse_args()
    root = Path(__file__).resolve().parent
    original_bytes = (root / "baseline-group366-audit_artifact.py").read_bytes()
    assert hashlib.sha256(original_bytes).hexdigest() == BASELINE_SHA256
    original = original_bytes.decode()
    text = original
    edits = []

    def replace(label, before, after, count=1):
        nonlocal text
        assert before != after
        assert text.count(before) == count, (label, text.count(before), count)
        positions = []
        start = 0
        for _ in range(count):
            position = text.index(before, start)
            positions.append(position)
            start = position + len(before)
        after_positions = [position + index * (len(after) - len(before))
                           for index, position in enumerate(positions)]
        edits.append({"label": label, "before": before, "after": after,
                      "count": count, "character_offsets_before_edit": positions,
                      "character_offsets_after_edit": after_positions})
        text = text.replace(before, after)

    replace("unbound actual run", "RUN = 48946068089", "RUN = 0")
    replace("unbound actual attempt", "ATTEMPT = 1", "ATTEMPT = 0")
    replace("unbound actual activation", 'HEAD = "bab1919d990086cd091d1bc324facdd5980ed968"', 'HEAD = "' + "0" * 40 + '"')
    replace("unbound actual workflow", "WORKFLOW = 450826311", "WORKFLOW = 0")
    replace("unbound actual job", "JOB = 150542068478", "JOB = 0")
    replace("session attribution", 'SESSION = "sess-20261211-2255-82f0"', 'SESSION = "' + SESSION + '"')
    for name, value in (
        ("source-check.py", "650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee"),
        ("source-request.json", "bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b"),
        ("source-workflow.yml", "b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b"),
        ("formal-lakefile.toml", "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c"),
    ):
        replace("unbound final pin " + name, '"' + name + '": "' + value + '"',
                '"' + name + '": "' + "0" * 64 + '"')
    replace("group labels", "Group366", "Group256", 2)
    replace("group schema and fields", "group366", "group256", 9)
    replace("session workflow and artifact suffix", "-82f0", "-8738", 2)
    replace("four original leaf identities", '"leaf10", "leaf11", "leaf12"',
            '"leaf06", "leaf07", "leaf08", "leaf09"', 4)
    replace("four wrapper identities", '"wrapper10", "wrapper11", "wrapper12"',
            '"wrapper06", "wrapper07", "wrapper08", "wrapper09"')
    replace("last original leaf seed", '"leaf12"', '"leaf09"', 2)
    replace("stock stage kinds", '["reduction"] * 3 + ["step"] * 3', '["reduction"] * 3 + ["step"] * 4')
    replace("original premise counts", "[4, 4, 3, 0, 0, 0]", "[4, 4, 4, 0, 0, 0, 0]")
    replace("four wrappers before closure", "validation_sources[:3]", "validation_sources[:4]", 3)
    replace("fifth validation source is closure", "validation_sources[3]", "validation_sources[4]", 4)
    replace("twelve source IDs", "len(all_sources) == 10", "len(all_sources) == 12")
    replace("twelve source modules", 'len({s["module"] for s in all_sources}) == 10',
            'len({s["module"] for s in all_sources}) == 12')
    replace("current trusted closure", "len(expected_inputs) == 104", "len(expected_inputs) == 109")
    replace("full command inventory", 'len(commands) == 34 and len({c["label"] for c in commands}) == 34',
            'len(commands) == 41 and len({c["label"] for c in commands}) == 41')
    replace("isolated and combined exact contract arity",
            '                expected_names = 8 if index < 3 else 4\n'
            '                need(len(audit["examples"]) == 4 and len(audit["axiom_names"]) == expected_names',
            '                expected_names = 8 if index < 4 else 5\n'
            '                expected_examples = 4 if index < 4 else 5\n'
            '                need(len(audit["examples"]) == expected_examples and len(audit["axiom_names"]) == expected_names')
    replace("seventeen native modules", 'len(native_rows) == len({r["module"] for r in native_rows}) == 14',
            'len(native_rows) == len({r["module"] for r in native_rows}) == 17')
    replace("twenty-one literal type checks", 'sum(len(audit["examples"]) for audit in audits) == 16',
            'sum(len(audit["examples"]) for audit in audits) == 21')
    replace("thirty-seven named axiom reports", 'sum(len(audit["axiom_names"]) for audit in audits) == 28',
            'sum(len(audit["axiom_names"]) for audit in audits) == 37')
    replace("seventy-four positioned messages", "audit_message_count == 56 and len(public_reports) == 28",
            "audit_message_count == 74 and len(public_reports) == 37")
    replace("exact limited conclusion description",
            "Authenticated six genuine stock stages and independent namespace-wrapper composition of exact quadrant.H2 for cases366 through375; other quadrant and root premises remain explicit",
            "Authenticated seven genuine stock stages and independent namespace-wrapper composition of exact quadrant.H1 for cases256 through365; other quadrant and root premises remain explicit")
    replace("verified runtime inventory in success report",
            "group256_closed=True, stock_stages=6, strict_compiler_passes=14, independent_kernel_passes=14,\n"
            "                exact_type_checks=16, public_axiom_reports=public_reports,",
            "group256_closed=True, stock_stages=7, strict_compiler_passes=17, independent_kernel_passes=17,\n"
            "                exact_type_checks=21, public_axiom_reports=public_reports,")
    replace("reject unbound identifiers and pins before any external evidence read",
            "    try:\n        metadata = {}",
            "    try:\n"
            "        need(all(isinstance(value, int) and value > 0 for value in (RUN, ATTEMPT, WORKFLOW, JOB))\n"
            "             and re.fullmatch(r\"[0-9a-f]{40}\", HEAD) is not None and HEAD != \"0\" * 40\n"
            "             and all(re.fullmatch(r\"[0-9a-f]{64}\", sha) is not None and sha != \"0\" * 64\n"
            "                     for sha in PINS.values()),\n"
            "             \"UNBOUND_READER: actual run/attempt/head/workflow/job and final independently reviewed source pins are required\")\n"
            "        metadata = {}")

    inverse = text
    for edit in reversed(edits):
        # Recorded positions disambiguate repeated zero pins and all other edits.
        for position in reversed(edit["character_offsets_after_edit"]):
            assert inverse[position:position + len(edit["after"])] == edit["after"], edit["label"]
            inverse = inverse[:position] + edit["before"] + inverse[position + len(edit["after"]):]
    assert inverse == original, "Reversing every recorded edit did not restore the exact baseline"
    before_functions = functions(original)
    after_functions = functions(text)
    helpers = []
    for name in IDENTICAL_HELPERS:
        assert before_functions[name] == after_functions[name], name
        helpers.append({"name": name, **fp(before_functions[name].encode()), "byte_identical": True})
    assert before_functions["expected_audit"].replace("Group366", "Group256") == after_functions["expected_audit"]
    old_calls = sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "need"
                    for n in ast.walk(ast.parse(original)))
    new_calls = sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "need"
                    for n in ast.walk(ast.parse(text)))
    assert old_calls == 116 and new_calls == 117
    assert "group366" not in text and "Group366" not in text and "82f0" not in text
    assert 'RUN = 0\nATTEMPT = 0\nHEAD = "' + "0" * 40 + '"\nWORKFLOW = 0\nJOB = 0' in text
    assert text.index("UNBOUND_READER:") < text.index('metadata[name] = json.loads')

    request_bytes = args.request.read_bytes()
    request = json.loads(request_bytes)
    stages = request["stages"]
    validation = request["validation_sources"]
    audits = request["audits"]
    assert request["schema"] == "e107-group256-stock-native-v1" and request["session"] == SESSION
    assert [s["id"] for s in stages] == ["root", "quadrant", "intermediate", "leaf06", "leaf07", "leaf08", "leaf09"]
    assert [s["hypothesis_count"] for s in stages] == [4, 4, 4, 0, 0, 0, 0]
    assert [s["id"] for s in validation] == ["wrapper06", "wrapper07", "wrapper08", "wrapper09", "close_group"]
    assert len(stages + validation) == 12
    assert len(request["upstream"]["trusted_files"] + request["canonical"]) == 109
    assert request["native_seed_stock_stage"] == "leaf09"
    assert [a["id"] for a in audits] == ["leaf06", "leaf07", "leaf08", "leaf09", "combined"]
    assert [len(a["examples"]) for a in audits] == [4, 4, 4, 4, 5]
    assert [len(a["axiom_names"]) for a in audits] == [8, 8, 8, 8, 5]
    assert len(stages + validation + audits) == 17
    render = render_function(text)
    generated = []
    previews = root / "draft-contract-previews"
    previews.mkdir(exist_ok=True)
    for audit in audits:
        data = render(audit)
        path = previews / (audit["module"] + ".lean")
        path.write_bytes(data)
        generated.append({"id": audit["id"], "module": audit["module"], **fp(data),
                          "examples": len(audit["examples"]), "axiom_names": len(audit["axiom_names"])})

    output = text.encode()
    candidate = root / "audit_artifact.py"
    assert not candidate.exists() or candidate.read_bytes() == output, "Refusing to overwrite a changed or bound reader"
    candidate.write_bytes(output)
    (root / "adaptation.patch").write_text("".join(difflib.unified_diff(
        original.splitlines(keepends=True), text.splitlines(keepends=True),
        fromfile="frozen-group366-reader", tofile="unbound-group256-reader")))
    report = {
        "status": "UNBOUND_READER_LOGIC_PREPARED_NOT_EXECUTED",
        "session_id": SESSION, "source_checkpoint": SOURCE_COMMIT,
        "baseline": fp(original_bytes), "reader": fp(output),
        "builder": fp(Path(__file__).read_bytes()),
        "reversible_edits": edits, "exact_inverse_restores_baseline": True,
        "identical_helpers": helpers, "expected_audit_label_only_change": True,
        "preserved_need_calls": old_calls, "need_calls_including_unbound_guard": new_calls,
        "draft_request": fp(request_bytes), "draft_request_is_final_pin": False,
        "draft_generated_contracts": generated,
        "expected_inventory": {"stock_stages": 7, "sources": 12, "native_modules": 17,
                               "trusted_inputs": 109, "wrapped_commands": 41,
                               "exact_types": 21, "axiom_reports": 37, "positioned_messages": 74},
        "actual_identity_bound": False, "final_source_pins_bound": False,
        "artifact_reader_executed": False, "new_lean_execution": False,
        "group256_closed": False, "all_990_proved": False, "publication_performed": False,
    }
    (root / "adaptation-report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "reader_sha256": report["reader"]["sha256"],
                      "edits": len(edits), "identical_helpers": len(helpers),
                      "guard_added": True, "reader_executed": False}, sort_keys=True))


if __name__ == "__main__":
    main()
