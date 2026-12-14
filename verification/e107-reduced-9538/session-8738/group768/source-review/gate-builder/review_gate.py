#!/usr/bin/env python3
"""Independently authenticate the frozen Group768 gate; never run its main or Lean."""
from pathlib import Path
import ast
import copy
import datetime
import hashlib
import json
import re
import subprocess
import yaml

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
GATE = GROUP / "gate"
OMA = REPO.parent / "oma"
PREFIX = "verification/e107-reduced-9538/session-8738/group768"
SOURCE = "b9a9f017778ebae19282673c63d1cf2363b8d712"
CLAIM = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
PEER = "19e49a62a29d8db737a4f3144834053b67e4be17"
ROOT_COMMIT = "ae6d33ac2615c421cf86405e6ba7f2945247c779"
BASE = "bab1919d990086cd091d1bc324facdd5980ed968"
BASE_PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate"
CURRENT_BASE = "9f84ae6f5f256cb9541eacce6336618f1ccb6c16"
PIN = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
CURRENT = "a8be7d492f91ec685f27c06039c0c0fd43705809"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
ROOT_TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
QUADRANT = ROOT + "_H4_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
EXPECTED = {
    "check.py": "a935bad13a79b5103cc26e07f7575c020613afaa270deb087380d53555b52e57",
    "request.json": "b0da4a963d50df643a2cbae9807f76a9e5d1dc19674c2df1f514edb7073ad529",
    "e107-packet-group768-8738.yml": "0d643434814824b03fa1f3c7b52acbf46a82f01f8f58a89ee7a03eb2f6aec808",
    "staging-manifest.json": "e76f793d6a0541f84288df977b293ba6fd9f3d7187d29d01bc5a225ca4bb154c",
    "build_group768_gate.py": "53456ae2ca6f5250a97e6cf4627df61b594ad45c0291b0815210f2f05e397d3c"}
BASE_PINS = {
    "check.py": "650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee",
    "request.json": "bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b",
    "e107-packet-group366-82f0.yml": "b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b",
    "current-request.json": "99416af68c43390171f062a43139cf3a7a2b5243fb3c3d0efc6a50394f80a416",
    "helper-source.py": "2485075013ccd3776f0a0e3fa509a61cbf0552298d3e15935f9e0d8f68bf008c",
    "peer-root-review.json": "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c"}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def from_git(repo, ref, path):
    return git(repo, "show", ref + ":" + path)


def funcs(text):
    return {node.name: ast.get_source_segment(text, node) for node in ast.walk(ast.parse(text))
            if isinstance(node, ast.FunctionDef) and node.name != "main"}


def literal_type(namespace, count, target):
    return " → ".join([namespace + ".H" + str(i) for i in range(1, count + 1)] + [target])


def need_count(text):
    return sum(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "need"
               for node in ast.walk(ast.parse(text)))


def main():
    raw = {name: (GATE / name).read_bytes() for name in EXPECTED}
    assert all(fp(raw[name])["sha256"] == digest for name, digest in EXPECTED.items())
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in BASE_PINS}
    assert all(fp(baseline[name])["sha256"] == digest for name, digest in BASE_PINS.items())
    for name in ("check.py", "request.json", "e107-packet-group366-82f0.yml"):
        assert baseline[name] == from_git(REPO, BASE, BASE_PREFIX + "/" + name)
    assert baseline["current-request.json"] == from_git(REPO, CURRENT_BASE,
        "verification/e107-reduced-9538/session-8738/group512/gate/request.json")

    staged = json.loads(raw["staging-manifest.json"])
    assert staged["source_checkpoint"] == SOURCE and staged["claim_commit"] == CLAIM
    assert staged["peer_quadrant_source_checkpoint"] == PEER
    assert staged["request_enabled"] is staged["live_workflow_included"] is False
    assert len(staged["files"]) == len({row["path"] for row in staged["files"]}) == 33
    for row in staged["files"]:
        path = REPO / row["path"]
        assert not path.is_symlink() and row["path"].startswith(PREFIX + "/gate/")
        assert fp(path.read_bytes()) == pin(row)
    assert {row["path"] for row in staged["files"]} == {
        str(path.relative_to(REPO)) for path in GATE.rglob("*")
        if path.is_file() and path != GATE / "staging-manifest.json"}
    live = ".github/workflows/e107-packet-group768-8738.yml"
    assert not (REPO / live).exists()

    # Authenticate the superseding descriptive-only builder correction.
    correction = (
        '    root_execution = request["root_prerequisite"]["first_required_execution"]\n'
        '    assert root_execution.count("Group512 checks") == 1\n'
        '    request["root_prerequisite"]["first_required_execution"] = root_execution.replace("Group512 checks", "Group768 checks")\n').encode()
    assert raw["build_group768_gate.py"].count(correction) == 1
    before_builder = raw["build_group768_gate.py"].replace(correction, b"")
    assert fp(before_builder)["sha256"] == "593076d9a802a11444022f7d76020a66977754f55c4faf5669e491ce1543972c"
    assert b'assert row == {"path": row["path"], **pin(all_inputs[row["path"]])}' in raw["build_group768_gate.py"]

    request = json.loads(raw["request.json"])
    old_request, current = json.loads(baseline["request.json"]), json.loads(baseline["current-request.json"])
    assert set(request) == set(current) | {"peer_quadrant_prerequisite"}
    assert request["schema"] == "e107-group768-stock-native-v1"
    assert request["session"] == "sess-20261214-0409-8738" and request["claim_commit"] == CLAIM
    assert request["enabled"] is False
    for key in ("runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"):
        assert request[key] == current[key]
    for key in ("runtime", "canonical", "execution", "proof_source_cap_bytes"):
        assert request[key] == old_request[key]
    assert request["proof_source_cap_bytes"] == 524288
    assert request["runtime"]["commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert request["runtime"]["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert request["runtime"]["lean_release"] == "4.33.1"
    for key in current["provenance"]:
        assert request["provenance"][key] == current["provenance"][key]
    assert set(request["provenance"]) == set(current["provenance"]) | {"group768"}
    provenance = request["provenance"]["group768"]
    assert provenance["source_checkpoint"] == SOURCE and provenance["claim_commit"] == CLAIM
    assert provenance["closed_interval"] == [768, 883]
    assert provenance["original_leaf_intervals"] == [[768, 793], [793, 823], [823, 883]]
    assert provenance["conditional_quadrant_interval"] == [768, 990]
    assert provenance["conditional_quadrant_hypothesis_count"] == 2
    assert provenance["other_quadrant_premises_not_discharged"] == [[883, 990]]
    for key in ("full_quadrant_proved", "all_990_proved", "registered_H2_proved", "publication_scope_claimed"):
        assert provenance[key] is False

    manifest_raw = (GROUP / "source-manifest.json").read_bytes()
    assert fp(manifest_raw)["sha256"] == "323866ad5c3a439e382808d802fc2b491fa7f8950dc012598becc99b7d740ec1"
    assert manifest_raw == from_git(REPO, SOURCE, PREFIX + "/source-manifest.json")
    manifest = json.loads(manifest_raw)
    assert manifest["peer_quadrant_source_written_or_claimed"] is False
    assert manifest["read_only_prerequisites"][1]["source_commit"] is None
    assert manifest["read_only_prerequisites"][1]["sha256"] is None
    rows = {row["id"]: row for row in manifest["written_sources"]}
    source_pins = {row["path"]: row for row in manifest["written_sources"] + manifest["read_only_prerequisites"][:1]}
    source_review = (GROUP / "source-review/review.json").read_bytes()
    assert fp(source_review)["sha256"] == "70f9d756c40fe6b2bee648a6b69bd3e817f679a6598441c83dba9f8142ceafef"
    assert source_review == (GATE / "independent-source-review.json").read_bytes()
    assert source_review == from_git(REPO, SOURCE, PREFIX + "/source-review/review.json")
    assert pin(provenance["source_manifest"]) == fp(manifest_raw)
    assert pin(provenance["independent_source_review"]) == fp(source_review)
    claim_raw = (GROUP / "claim.json").read_bytes()
    assert fp(claim_raw)["sha256"] == "62adb60f13a2f71369edfa8774a8e83558201581971609e69fe4943461a8b97a"
    assert claim_raw == from_git(REPO, CLAIM, PREFIX + "/claim.json")

    peer_review_raw = (GATE / "peer-quadrant-review.json").read_bytes()
    assert peer_review_raw == (GROUP / "source-review/peer-quadrant/review.json").read_bytes()
    assert fp(peer_review_raw)["sha256"] == "ff4801419c2308d00463b07268ea6b080403821a38b34740d524554360e2dd83"
    peer_review = json.loads(peer_review_raw)
    peer_readback_raw = (GATE / "peer-quadrant-readback.json").read_bytes()
    assert peer_readback_raw == (GROUP / "provenance/peer-quadrant-native-readback.json").read_bytes()
    assert fp(peer_readback_raw)["sha256"] == "d50cb54468125e17a42cef355059a78667f90ae308aaaed7bda9e43953302263"
    peer_binding = request["peer_quadrant_prerequisite"]
    assert peer_binding["source"] == peer_review["source"]
    assert peer_binding["source"]["source_commit"] == PEER
    assert peer_binding["owner"] == "sess-20261214-0409-8f15"
    assert peer_binding["scope"] == "e107_fourth_quadrant_original_reducer_8f15"
    assert peer_binding["historical_pending_manifest_preserved"] is True
    for key in ("source_edit_or_claim_transfer", "prior_Lean_or_kernel_acceptance_inferred", "both_quadrant_premises_discharged"):
        assert peer_binding[key] is False
    assert pin(peer_binding["review"]) == fp(peer_review_raw)
    assert pin(peer_binding["native_readback"]) == fp(peer_readback_raw)
    source_pins[peer_review["source"]["path"]] = peer_review["source"]

    trusted = request["upstream"]["trusted_files"] + request["canonical"]
    assert len(request["upstream"]["trusted_files"]) == 103 and len(request["canonical"]) == 6
    assert len(trusted) == len({row["path"] for row in trusted}) == 109
    for row in trusted:
        original = from_git(OMA, PIN, row["path"])
        assert fp(original) == pin(row)
        assert git(OMA, "rev-parse", CURRENT + ":" + row["path"]).decode().strip() == row["git_blob"]
    tools_tree = git(OMA, "rev-parse", PIN + ":tools").decode().strip()
    assert tools_tree == git(OMA, "rev-parse", CURRENT + ":tools").decode().strip() == request["upstream"]["tools_tree"]
    tool_paths = set(git(OMA, "ls-tree", "-r", "--name-only", PIN, "--", "tools").decode().splitlines())
    data_paths = {"data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"}
    assert len(tool_paths) == 98
    assert {row["path"] for row in request["upstream"]["trusted_files"]} == tool_paths | data_paths
    assert json.loads(from_git(OMA, PIN, "data/catalog.json"))["meta"]["upstreamCommit"] == request["runtime"]["commit"]
    comparison_raw = (GATE / "current-input-comparison.json").read_bytes()
    assert fp(comparison_raw)["sha256"] == "6ab9785f10419d56e8dc3b425b7acdabe0a8c359a0af82324904e1cd5e28d1a4"
    comparison = json.loads(comparison_raw)
    assert comparison["old_commit"] == PIN and comparison["new_commit"] == CURRENT
    assert comparison["trusted_files_compared"] == 109 and comparison["changed_files"] == []
    assert comparison["tools_tree_before"] == comparison["tools_tree_after"] == tools_tree
    assert pin(provenance["current_upstream_input_comparison"]) == fp(comparison_raw)

    changes = [("Group366", "Group768"), ("group366", "group768"),
               ("sess-20261211-2255-82f0", "sess-20261214-0409-8738"),
               ("_82f0", "_8738"), ("CloseGroup82f0", "CloseGroup8738")]
    for before, after in (("10", "30"), ("11", "31"), ("12", "32")):
        changes.extend((prefix + before, prefix + after) for prefix in ("leaf", "wrapper", "Leaf"))
    changes.extend([("[4, 4, 3, 0, 0, 0]", "[4, 2, 3, 0, 0, 0]"),
                    ("unconditional quadrant.H2 composition", "unconditional quadrant.H1 composition"),
                    ("cases366 through375", "cases768 through882")])
    adaptation = json.loads((GATE / "adaptation-review.json").read_bytes())
    text = baseline["check.py"].decode()
    assert len(changes) == len(adaptation["driver"]["reversible_exact_changes"]) == 17
    for (before, after), edit in zip(changes, adaptation["driver"]["reversible_exact_changes"]):
        assert edit["old"] == before and edit["new"] == after
        assert text.count(before) == edit["occurrences"] and after not in text
        text = text.replace(before, after)
    assert text.encode() == raw["check.py"]
    inverse = text
    for before, after in reversed(changes):
        inverse = inverse.replace(after, before)
    assert inverse.encode() == baseline["check.py"]
    helper_before, helper_after = funcs(baseline["check.py"].decode()), funcs(text)
    assert helper_before == helper_after and len(helper_after) == 17
    for name, body in helper_after.items():
        assert hashlib.sha256(body.encode()).hexdigest() == adaptation["driver"]["helper_body_sha256"][name]
    assert need_count(text) == need_count(baseline["check.py"].decode())
    assert "len(introduced) <= 6" in helper_after["candidate_ancestors"]
    assert adaptation["bounded_static_helper_adaptations"] == [
        {"helper": "source_contracts", "old": '"source_count": 12', "new": '"source_count": 10'},
        {"helper": "source_contracts", "old": "four_original_leaf_audits_isolated", "new": "three_original_leaf_audits_isolated"},
        {"helper": "closure_tests", "old": "eighth-distinct-introduced-module", "new": "seventh-distinct-introduced-module"},
        {"helper": "closure_tests", "old": "assert len(cases) == 14", "new": "assert len(cases) == 13"}]

    stages, validation, audits = request["stages"], request["validation_sources"], request["audits"]
    assert stages[0] == current["stages"][0]
    assert [row["id"] for row in stages] == ["root", "quadrant", "intermediate", "leaf30", "leaf31", "leaf32"]
    assert [row["hypothesis_count"] for row in stages] == [4, 2, 3, 0, 0, 0]
    assert [row["expected"]["type"] for row in stages] == ["reduction"] * 3 + ["step"] * 3
    assert [row["id"] for row in validation] == ["wrapper30", "wrapper31", "wrapper32", "close_group"]
    assert request["native_seed_stock_stage"] == "leaf32"
    assert staged["bound_stock_sources"] == stages and staged["bound_validation_sources"] == validation
    source_refs = []
    for row in stages + validation:
        actual = (REPO / row["source_path"]).read_bytes()
        assert fp(actual) == pin(row) == pin(source_pins[row["source_path"]])
        commit = ROOT_COMMIT if row["id"] == "root" else PEER if row["id"] == "quadrant" else SOURCE
        assert actual == from_git(REPO, commit, row["source_path"])
        assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", actual.decode(), re.M) == row["imports"]
        assert len(actual) <= 524288
        source_refs.append({"id": row["id"], "path": row["source_path"], "source_commit": commit, **fp(actual)})
    assert [row["module"] for row in stages[:3]] == [name.replace("OMA.", "OMAReductions.", 1) for name in (ROOT, QUADRANT, INTERMEDIATE)]
    assert stages[0]["imports"] == [request["canonical"][-1]["module"]]
    assert stages[1]["imports"] == [stages[0]["module"]] and stages[2]["imports"] == [stages[1]["module"]]
    assert all(row["imports"] == [stages[2]["module"]] for row in stages[3:] + validation[:3])
    assert validation[-1]["imports"] == [row["module"] for row in validation[:3]]
    assert validation[-1]["target"] == stages[2]["expected"]["target"] == QUADRANT + ".H1"
    assert validation[-1]["hypothesis_count"] == 0
    assert stages[0]["expected"]["target"] == ROOT_TARGET and stages[1]["expected"]["target"] == ROOT + ".H4"
    root_binding = copy.deepcopy(request["root_prerequisite"])
    assert root_binding["first_required_execution"] == "The unmodified stock root check precedes quadrant and Group768 checks; failure aborts descendants."
    root_binding["first_required_execution"] = root_binding["first_required_execution"].replace("Group768 checks", "Group512 checks")
    assert root_binding == current["root_prerequisite"]
    assert root_binding["prior_Lean_or_kernel_acceptance_inferred"] is root_binding["four_root_premises_discharged"] is False
    assert root_binding["source_checkpoint"] == ROOT_COMMIT
    assert pin(root_binding["source"]) == pin(stages[0])
    assert pin(root_binding["independent_review"]) == fp(baseline["peer-root-review.json"])

    expected_common = [
        {"type": literal_type(ROOT, 4, ROOT_TARGET), "term": ROOT + ".main"},
        {"type": literal_type(QUADRANT, 2, ROOT + ".H4"), "term": QUADRANT + ".main"},
        {"type": literal_type(INTERMEDIATE, 3, QUADRANT + ".H1"), "term": INTERMEDIATE + ".main"}]
    assert expected_common[1]["type"] == peer_review["literal_type"] == peer_binding["exact_literal_type"]
    assert expected_common[2]["type"] == rows["intermediate"]["literal_type"]
    assert expected_common[0]["type"] == json.loads(baseline["peer-root-review.json"])["literal_main_type"]
    names = [ROOT + suffix for suffix in (".main", ".refuted_iff_raw", ".trace_start", ".trace_extend", ".trace_finalize")]
    names += [QUADRANT + ".main", INTERMEDIATE + ".main", "OMA.solution"]
    for index, audit in enumerate(audits[:3], 1):
        number = index + 29
        assert audit["id"] == "leaf" + str(number)
        assert audit["module"] == "E107Group768OriginalAudit" + str(number) + "_8738"
        assert audit["imports"] == [stages[index + 2]["module"]]
        assert audit["examples"] == expected_common + [{"type": INTERMEDIATE + ".H" + str(index), "term": "OMA.solution"}]
        assert audit["axiom_names"] == names
        assert validation[index - 1]["theorem"] == "E107Group768Leaf" + str(number) + "_8738.OMA.solution"
        assert validation[index - 1]["target"] == INTERMEDIATE + ".H" + str(index)
    combined = audits[3]
    assert combined["id"] == "combined" and combined["imports"] == [validation[-1]["module"]]
    assert combined["examples"] == [{"type": row["target"], "term": row["theorem"]} for row in validation]
    assert combined["axiom_names"] == [row["theorem"] for row in validation]
    assert len(stages) == 6 and len(stages + validation) == 10 and len(audits) == 4
    assert len({row["module"] for row in stages + validation + audits}) == 14
    assert sum(len(row["examples"]) for row in audits) == 16
    assert sum(len(row["axiom_names"]) for row in audits) == 28
    assert len(stages) + 2 * (len(stages + validation) + len(audits)) == 34

    # The pure rendering helper is the sole reader function evaluated, never reader main.
    reader_raw = (GROUP / "reader/audit_artifact.py").read_bytes()
    assert fp(reader_raw)["sha256"] == "04fd476782d14e28bbb254d6c2a18d9797943d17d18b5fdd01591781fbcc4111"
    reader_review_raw = (GROUP / "source-review/unbound-reader/review.json").read_bytes()
    assert fp(reader_review_raw)["sha256"] == "63ca8b3b75f920e994a502a1b98dae50f2d3e0afde309209bf8045ae4e505ef6"
    nodes = [node for node in ast.parse(reader_raw).body if isinstance(node, ast.FunctionDef) and node.name == "expected_audit"]
    assert len(nodes) == 1
    renderer = {}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), "isolated-pure-contract-renderer", "exec"), renderer)
    previews = []
    preview_dir = HERE / "audit-contract-previews"
    preview_dir.mkdir(exist_ok=True)
    for audit in audits:
        lines = ["import " + name for name in audit["imports"]]
        lines += ["", "/-! Exact Group768 " + audit["id"] + " public type and axiom contracts. -/", ""]
        lines += ["example : " + row["type"] + " := " + row["term"] for row in audit["examples"]] + [""]
        for name in audit["axiom_names"]:
            lines += ["#check " + name, "#print axioms " + name]
        preview = ("\n".join(lines) + "\n").encode()
        assert preview == renderer["expected_audit"](audit)
        (preview_dir / (audit["module"] + ".lean")).write_bytes(preview)
        previews.append({"id": audit["id"], "module": audit["module"], **fp(preview),
                         "literal_examples": len(audit["examples"]), "named_reports": len(audit["axiom_names"])})

    lint_raw = (GATE / "current-lint/review.json").read_bytes()
    assert lint_raw == (GROUP / "source-review/current-lint/review.json").read_bytes()
    assert fp(lint_raw)["sha256"] == "5b78e8f97c88772722f78b868770dfb740337718834ffba0fe632482d9ace5b4"
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and lint["upstream_pin"] == PIN
    assert len(lint["stages"]) == 6 and len(lint["inputs"]) == 12
    assert {row["path"] for row in lint["inputs"]} == {"tools/lint.py"} | data_paths | {row["path"] for row in request["canonical"]}
    trusted_map = {row["path"]: row for row in trusted}
    for row in lint["inputs"]:
        assert row == {"path": row["path"], **pin(trusted_map[row["path"]])}
    for actual, stage in zip(lint["stages"], stages):
        assert actual["id"] == stage["id"] and actual["source"] == pin(stage)
        assert actual["source_path"] == stage["source_path"]
        assert actual["path"] == stage["path"] and actual["hypothesis_count"] == stage["hypothesis_count"]
        assert actual["exit_code"] == 0 and actual["verdict"]["ok"] is True
        assert actual["verdict"]["errors"] == [] and actual["stderr"]["bytes"] == 0
        for key, value in stage["expected"].items():
            if key not in ("verdict", "reason"):
                assert actual["verdict"][key] == value
        assert stage["expected"]["verdict"] == "accepted"
        assert stage["expected"]["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
        for suffix in ("stdout", "stderr"):
            stream = (GATE / "current-lint" / (stage["id"] + "." + suffix)).read_bytes()
            assert stream == (GROUP / "source-review/current-lint" / (stage["id"] + "." + suffix)).read_bytes()
            assert fp(stream) == actual[suffix]
    assert lint["lean_executed"] is lint["kernel_acceptance_claimed"] is False
    tests = json.loads((GATE / "import-closure-tests.json").read_bytes())
    assert tests["test_count"] == len(tests["tests"]) == 13
    assert tests["driver_sha256"] == EXPECTED["check.py"] and tests["request_sha256"] == EXPECTED["request.json"]
    assert tests["executed_driver_main"] is tests["executed_Lean_or_CI"] is False
    assert all(row["pass"] is True for row in tests["tests"])
    assert [row["case"] for row in tests["tests"]] == ["actual-" + row["id"] for row in stages] + [
        "unknown-import", "not-yet-introduced-ancestor", "candidate-cycle", "sibling-proof-as-ancestor",
        "duplicate-introduced-module", "seventh-distinct-introduced-module", "unrelated-earlier-reduction-excluded"]
    contracts = json.loads((GATE / "source-contract-review.json").read_bytes())
    assert contracts["source_count"] == len(contracts["sources"]) == 10
    for record, stage in zip(contracts["sources"], stages + validation):
        assert record["id"] == stage["id"] and record["path"] == stage["source_path"] and pin(record) == pin(stage)
        assert record["imports"] == stage["imports"]
        source = (REPO / stage["source_path"]).read_text()
        assert source.count(record["exact_public_declaration"]) == 1

    workflow_text = baseline["e107-packet-group366-82f0.yml"].decode().replace("Group366", "Group768").replace("group366", "group768")
    workflow_text = workflow_text.replace("-82f0", "-8738").replace("verification 82f0", "verification 8738")
    workflow_text = workflow_text.replace("verification/e107-reduced-9538/session-8738/canonical-packet/group768/gate", PREFIX + "/gate")
    workflow_text = workflow_text.replace(old_request["upstream"]["commit"], PIN)
    start, end = workflow_text.index("    paths:\n"), workflow_text.index("permissions:\n")
    trigger_paths = [PREFIX + "/gate/check.py", PREFIX + "/gate/request.json", live] + [row["source_path"] for row in stages + validation]
    workflow_text = workflow_text[:start] + "    paths:\n" + "".join("      - '" + path + "'\n" for path in trigger_paths) + workflow_text[end:]
    start = workflow_text.index("          sparse-checkout: |\n")
    end = workflow_text.index("      - name: Preserve the actual workflow", start)
    checkout_paths = [PREFIX + "/gate/", stages[0]["source_path"], stages[1]["source_path"], "lemmas/E107Session8738/PacketGroups/Group768/", live]
    workflow_text = workflow_text[:start] + "          sparse-checkout: |\n" + "".join("            /" + path + "\n" for path in checkout_paths) + workflow_text[end:]
    assert workflow_text.encode() == raw["e107-packet-group768-8738.yml"]
    workflow = yaml.load(workflow_text, Loader=yaml.BaseLoader)
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["jobs"]["canonical"]["timeout-minutes"] == "335"
    assert workflow["on"]["push"]["paths"] == trigger_paths
    assert re.findall(r"uses: (\S+)", workflow_text) == re.findall(r"uses: (\S+)", baseline["e107-packet-group366-82f0.yml"].decode())
    assert "persist-credentials: false" in workflow_text and "if: always()" in workflow_text
    assert "sudo fallocate -l 16G" in workflow_text and "retention-days: 30" in workflow_text
    assert request["workflow_path"] == live

    # Preserve the exact disabled review boundary for the later enablement delta.
    (HERE / "reviewed-disabled-request.json").write_bytes(raw["request.json"])
    (HERE / "reviewed-disabled-staging-manifest.json").write_bytes(raw["staging-manifest.json"])
    assert raw["request.json"].count(b'"enabled": false') == 1
    enabled = raw["request.json"].replace(b'"enabled": false', b'"enabled": true', 1)
    enabled_obj = copy.deepcopy(request)
    enabled_obj["enabled"] = True
    assert json.loads(enabled) == enabled_obj
    assert fp(enabled) == {"bytes": 84517, "sha256": "dfd2c9b372ed776c99b4986e22f5f1e4067b8c363a1e1cdb0b76b4eafcee1673",
                           "git_blob": "c3d73c48dcfa6d4554bfa139afdd250127f57b31"}
    report = {
        "status": "INDEPENDENT_EXACT_GATE_REVIEW_PASS_LEAN_AND_CI_NOT_EXECUTED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "source_checkpoint": SOURCE, "accepted_group366_baseline": BASE,
        "current_controls_baseline": CURRENT_BASE, "peer_source_checkpoint": PEER,
        "pinned_files": {name: fp(value) for name, value in raw.items()},
        "source_manifest": fp(manifest_raw), "independent_source_review": fp(source_review),
        "review_script": fp(Path(__file__).read_bytes()), "staged_files_authenticated": 33,
        "source_modules_authenticated_at_exact_immutable_commits": source_refs,
        "historical_pending_manifest_preserved_and_peer_resolved_separately": True,
        "peer_ownership_unchanged": True, "peer_source_review": fp(peer_review_raw),
        "peer_native_readback": fp(peer_readback_raw),
        "driver_reversible_substitution_families": 17, "all_17_helpers_byte_identical": True,
        "driver_need_predicate_count_unchanged": need_count(text),
        "candidate_ancestry_bound_unchanged_from_accepted_three_leaf_baseline": 6,
        "superseding_builder_description_fix_only": {"before_sha256": fp(before_builder)["sha256"],
            "after_sha256": fp(raw["build_group768_gate.py"])["sha256"], "exact_inverse_passed": True,
            "field": "root_prerequisite.first_required_execution", "old_text": "Group512 checks", "new_text": "Group768 checks"},
        "upstream_pin": PIN, "current_comparison_commit": CURRENT,
        "all_109_trusted_bytes_and_complete_98_file_tools_tree_authenticated": True,
        "tools_tree": tools_tree, "runtime_execution_source_caps_and_axiom_controls_unchanged": True,
        "stock_hypothesis_counts": [4, 2, 3, 0, 0, 0], "literal_reduction_contracts": expected_common,
        "independently_rendered_audit_contracts": previews,
        "unbound_reader": fp(reader_raw), "independent_unbound_reader_review": fp(reader_review_raw),
        "reader_exact_four_audit_contracts_match": True,
        "inventories": {"stock_stages": 6, "source_modules": 10, "generated_audits": 4,
            "strict_compiler_fresh_kernel_pairs": 14, "literal_types": 16, "named_axiom_reports": 28,
            "positioned_messages": 56, "wrapped_commands": 34},
        "existing_13_bounded_ancestry_tests_authenticated_without_rerun": True,
        "static_lint": {**fp(lint_raw), "six_raw_stream_pairs_reused_exactly": True, "rerun": False},
        "workflow_only_scope_paths_labels_and_verified_current_upstream_pin_changed": True,
        "workflow_actions_permissions_resources_timeouts_and_always_upload_unchanged": True,
        "unconditional_closure_target": QUADRANT + ".H1", "closed_interval": [768, 883],
        "other_quadrant_premises_not_discharged": [[883, 990]],
        "prospective_enabled_request": fp(enabled),
        "enablement_only_permitted_request_delta": {"enabled": {"from": False, "to": True}},
        "live_workflow_present_at_review": False, "gate_main_executed": False, "Lean_executed": False,
        "reader_main_executed": False, "CI_executed_by_review": False, "group768_proved": False,
        "all_990_proved": False, "publication_performed": False,
        "next_step": "Prepare the exact reviewed enabled request and deterministic metadata under parent authorization, verify that narrow delta, then let the sole Git steward activate. Bind the actual run and authenticate its original artifact before claiming proof acceptance."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **fp(target.read_bytes()),
                      "prospective_enabled_request": fp(enabled)}))


if __name__ == "__main__":
    main()
