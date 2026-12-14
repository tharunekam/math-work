#!/usr/bin/env python3
"""Independent exact Group512 gate review; does not invoke the gate or Lean."""
from pathlib import Path
import ast
import copy
import datetime
import difflib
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
PREFIX = "verification/e107-reduced-9538/session-8738/group512"
SOURCE = "e97e6dd4e16a76ac136ac6230a71d93c551d29cd"
CLAIM = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
BASE = "beaf2d28b5cf673e6ff11abd3f3de3d85aef665d"
BASE_PREFIX = "verification/e107-reduced-9538/session-8738/group256/gate/rebound"
PIN = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
CURRENT = "f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
ROOT_TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
QUADRANT = ROOT + "_H3_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"
EXPECTED = {
    "check.py": "f2201e4029e3c728003c09087d70d2e613c130203d23cdb809dfe8b0e951c696",
    "request.json": "f715886d43325f5034b267e995aedd9884bd2e5b6a211d7e1662eca142d7a905",
    "e107-packet-group512-8738.yml": "d341c6a9f74ce8e891240ebb15ebf27750cd3e709b83dc2eaa17ea6ab55c0d33",
    "staging-manifest.json": "918e6b37ed541c8f21867bf275637c0f313074735fb28f70bf76686ee9e357d0",
    "build_group512_gate.py": "9466addc087a1519a7e88caa17295034cb9e7791d96e67aa71fdd9d7007732b3"}
BASE_PINS = {
    "check.py": "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66",
    "request.json": "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58",
    "e107-packet-group256-8738.yml": "825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42",
    "staging-manifest.json": "b8c99373a82dcc61fa82f41392cb640c5b7aaedd4ada1e370a004b103e5020c0",
    "helper-source.py": "2485075013ccd3776f0a0e3fa509a61cbf0552298d3e15935f9e0d8f68bf008c",
    "peer-root-review.json": "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c",
    "independent-gate-review.json": "ebf48e755eeeaa4d87a752eeec30f8d032b9e11f7d169fc51480c22e8031d19b",
    "current-input-comparison.json": "4b94e70f48c549fdedccb65aa1199e72c2d0632c8a270077b6bd1ca4760e7872"}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def from_git(repo, ref, path):
    return git(repo, "show", ref + ":" + path)


def funcs(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, ast.FunctionDef) and n.name != "main"}


def literal_type(namespace, count, target):
    return " → ".join([namespace + ".H" + str(i) for i in range(1, count + 1)] + [target])


def main():
    raw = {name: (GATE / name).read_bytes() for name in EXPECTED}
    assert all(fp(raw[name])["sha256"] == sha for name, sha in EXPECTED.items())
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in BASE_PINS}
    assert all(fp(baseline[name])["sha256"] == sha for name, sha in BASE_PINS.items())
    for name in ("check.py", "request.json", "e107-packet-group256-8738.yml", "staging-manifest.json"):
        assert baseline[name] == from_git(REPO, BASE, BASE_PREFIX + "/" + name)
    staged = json.loads(raw["staging-manifest.json"])
    assert staged["source_checkpoint"] == SOURCE and staged["claim_commit"] == CLAIM
    assert staged["request_enabled"] is staged["live_workflow_included"] is False
    assert len(staged["files"]) == len({r["path"] for r in staged["files"]}) == 35
    for row in staged["files"]:
        path = REPO / row["path"]
        assert not path.is_symlink() and row["path"].startswith(PREFIX + "/gate/")
        assert fp(path.read_bytes()) == pin(row)
    expected_gate_paths = {str(p.relative_to(REPO)) for p in GATE.rglob("*")
                           if p.is_file() and p.name != "staging-manifest.json"}
    # The baseline staging-manifest is indexed; only the outer manifest is excluded.
    expected_gate_paths.add(PREFIX + "/gate/baseline/staging-manifest.json")
    assert {r["path"] for r in staged["files"]} == expected_gate_paths
    assert not (REPO / ".github/workflows/e107-packet-group512-8738.yml").exists()

    builder = raw["build_group512_gate.py"]
    new_line = b'assert row == {"path": row["path"], **pin(all_inputs[row["path"]])}'
    old_line = b'assert row == all_inputs[row["path"]]'
    assert builder.count(new_line) == 1
    original_builder = builder.replace(new_line, old_line)
    assert fp(original_builder)["sha256"] == "1656254f76b75654320b750e6e3005dbfdaf42cd8646ae9639ea446d13d662f8"
    assert (HERE / "builder-before-lint-projection.py").read_bytes() == original_builder

    request, old_request = json.loads(raw["request.json"]), json.loads(baseline["request.json"])
    assert request.keys() == old_request.keys()
    assert request["schema"] == "e107-group512-stock-native-v1"
    assert request["session"] == "sess-20261214-0409-8738" and request["claim_commit"] == CLAIM
    assert request["enabled"] is False
    for key in ("runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"):
        assert request[key] == old_request[key]
    assert request["proof_source_cap_bytes"] == 524288
    assert request["runtime"]["commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert request["runtime"]["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert request["runtime"]["lean_release"] == "4.33.1"
    for key in old_request["provenance"]:
        assert request["provenance"][key] == old_request["provenance"][key]
    assert set(request["provenance"]) == set(old_request["provenance"]) | {"group512"}
    provenance = request["provenance"]["group512"]
    assert provenance["source_checkpoint"] == SOURCE and provenance["claim_commit"] == CLAIM
    assert provenance["closed_interval"] == [512, 657]
    assert provenance["conditional_quadrant_hypothesis_count"] == 3
    assert provenance["other_quadrant_premises_not_discharged"] == [[657, 716], [716, 768]]
    for key in ("full_quadrant_proved", "all_990_proved", "registered_H2_proved", "publication_scope_claimed"):
        assert provenance[key] is False

    manifest_raw = (GROUP / "source-manifest.json").read_bytes()
    assert fp(manifest_raw)["sha256"] == "98f701161ef8dbe2634edef52c18f9c74afdf9b2efc7207a931ed11fac65348f"
    assert manifest_raw == from_git(REPO, SOURCE, PREFIX + "/source-manifest.json")
    manifest = json.loads(manifest_raw)
    rows = {r["id"]: r for r in manifest["written_sources"]}
    source_pins = {r["path"]: r for r in manifest["written_sources"] + manifest["read_only_prerequisites"]}
    source_review = (GROUP / "source-review/review.json").read_bytes()
    assert fp(source_review)["sha256"] == "cc074b7d9216eda29bba9560adc4109afeb498c3deb7e1d5e3d6c2a5fc71a097"
    assert source_review == (GATE / "independent-source-review.json").read_bytes()
    assert source_review == from_git(REPO, SOURCE, PREFIX + "/source-review/review.json")
    assert pin(provenance["source_manifest"]) == fp(manifest_raw)
    assert pin(provenance["independent_source_review"]) == fp(source_review)

    trusted = request["upstream"]["trusted_files"] + request["canonical"]
    assert len(request["upstream"]["trusted_files"]) == 103 and len(request["canonical"]) == 6
    assert len(trusted) == len({r["path"] for r in trusted}) == 109
    trusted_records = []
    for row in trusted:
        original = from_git(OMA, PIN, row["path"])
        assert fp(original) == pin(row)
        assert git(OMA, "rev-parse", CURRENT + ":" + row["path"]).decode().strip() == row["git_blob"]
        trusted_records.append({"path": row["path"], **fp(original)})
    tools_tree = git(OMA, "rev-parse", PIN + ":tools").decode().strip()
    assert tools_tree == git(OMA, "rev-parse", CURRENT + ":tools").decode().strip() == request["upstream"]["tools_tree"]
    tool_paths = set(git(OMA, "ls-tree", "-r", "--name-only", PIN, "--", "tools").decode().splitlines())
    assert len(tool_paths) == 98
    assert {r["path"] for r in request["upstream"]["trusted_files"]} == tool_paths | {
        "data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"}
    catalog = json.loads(from_git(OMA, PIN, "data/catalog.json"))
    assert catalog["meta"]["upstreamCommit"] == request["runtime"]["commit"]
    comparison_raw = (GATE / "current-input-comparison.json").read_bytes()
    assert fp(comparison_raw)["sha256"] == "1e7fdbf526c679cb3503b1d1722048e20a2600a4dabf56e115f1cdbf3b12f009"
    comparison = json.loads(comparison_raw)
    assert comparison["old_commit"] == PIN and comparison["new_commit"] == CURRENT
    assert comparison["trusted_files_compared"] == 109 and comparison["changed_files"] == []

    changes = [("Group256", "Group512"), ("group256", "group512")]
    for before, after in (("06", "19"), ("07", "20"), ("08", "21"), ("09", "22")):
        changes.extend((prefix + before, prefix + after) for prefix in ("leaf", "wrapper", "Leaf"))
    changes += [("[4, 4, 4, 0, 0, 0, 0]", "[4, 3, 4, 0, 0, 0, 0]"), ("cases256 through365", "cases512 through656")]
    adaptation = json.loads((GATE / "adaptation-review.json").read_bytes())
    text = baseline["check.py"].decode()
    assert len(changes) == len(adaptation["driver"]["reversible_exact_changes"]) == 16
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
    def need_count(source):
        return sum(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "need"
                   for n in ast.walk(ast.parse(source)))
    assert need_count(text) == need_count(baseline["check.py"].decode())
    assert "len(introduced) <= 7" in helper_after["candidate_ancestors"]

    stages, validation, audits = request["stages"], request["validation_sources"], request["audits"]
    assert stages[0] == old_request["stages"][0]
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf19", "leaf20", "leaf21", "leaf22"]
    assert [r["hypothesis_count"] for r in stages] == [4, 3, 4, 0, 0, 0, 0]
    assert [r["expected"]["type"] for r in stages] == ["reduction"] * 3 + ["step"] * 4
    assert [r["id"] for r in validation] == ["wrapper19", "wrapper20", "wrapper21", "wrapper22", "close_group"]
    assert request["native_seed_stock_stage"] == "leaf22"
    assert staged["bound_stock_sources"] == stages and staged["bound_validation_sources"] == validation
    for row in stages + validation:
        actual = (REPO / row["source_path"]).read_bytes()
        assert fp(actual) == pin(row) == pin(source_pins[row["source_path"]])
        assert actual == from_git(REPO, SOURCE, row["source_path"])
        assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", actual.decode(), re.M) == row["imports"]
    assert [r["module"] for r in stages[:3]] == [x.replace("OMA.", "OMAReductions.", 1) for x in (ROOT, QUADRANT, INTERMEDIATE)]
    assert stages[0]["imports"] == [request["canonical"][-1]["module"]]
    assert stages[1]["imports"] == [stages[0]["module"]] and stages[2]["imports"] == [stages[1]["module"]]
    assert all(r["imports"] == [stages[2]["module"]] for r in stages[3:] + validation[:4])
    assert validation[-1]["imports"] == [r["module"] for r in validation[:4]]
    assert validation[-1]["target"] == stages[2]["expected"]["target"] == QUADRANT + ".H1"
    assert validation[-1]["hypothesis_count"] == 0
    assert stages[0]["expected"]["target"] == ROOT_TARGET and stages[1]["expected"]["target"] == ROOT + ".H3"
    root_binding = request["root_prerequisite"]
    assert root_binding["prior_Lean_or_kernel_acceptance_inferred"] is root_binding["four_root_premises_discharged"] is False
    assert root_binding["source_checkpoint"] == "ae6d33ac2615c421cf86405e6ba7f2945247c779"
    assert pin(root_binding["source"]) == pin(stages[0])
    assert pin(root_binding["independent_review"]) == fp(baseline["peer-root-review.json"])

    expected_common = [
        {"type": literal_type(ROOT, 4, ROOT_TARGET), "term": ROOT + ".main"},
        {"type": literal_type(QUADRANT, 3, ROOT + ".H3"), "term": QUADRANT + ".main"},
        {"type": literal_type(INTERMEDIATE, 4, QUADRANT + ".H1"), "term": INTERMEDIATE + ".main"}]
    assert expected_common[1]["type"] == rows["quadrant"]["literal_type"]
    assert expected_common[2]["type"] == rows["intermediate"]["literal_type"]
    assert expected_common[0]["type"] == json.loads(baseline["peer-root-review.json"])["literal_main_type"]
    names = [ROOT + suffix for suffix in (".main", ".refuted_iff_raw", ".trace_start", ".trace_extend", ".trace_finalize")]
    names += [QUADRANT + ".main", INTERMEDIATE + ".main", "OMA.solution"]
    for index, audit in enumerate(audits[:4], 1):
        number = index + 18
        assert audit["id"] == "leaf" + str(number)
        assert audit["module"] == "E107Group512OriginalAudit" + str(number) + "_8738"
        assert audit["imports"] == [stages[index + 2]["module"]]
        assert audit["examples"] == expected_common + [{"type": INTERMEDIATE + ".H" + str(index), "term": "OMA.solution"}]
        assert audit["axiom_names"] == names
        assert validation[index - 1]["theorem"] == "E107Group512Leaf" + str(number) + "_8738.OMA.solution"
        assert validation[index - 1]["target"] == INTERMEDIATE + ".H" + str(index)
    combined = audits[4]
    assert combined["id"] == "combined" and combined["imports"] == [validation[-1]["module"]]
    assert combined["examples"] == [{"type": r["target"], "term": r["theorem"]} for r in validation]
    assert combined["axiom_names"] == [r["theorem"] for r in validation]
    assert len(stages) == 7 and len(stages + validation) == 12 and len(audits) == 5
    assert len({r["module"] for r in stages + validation + audits}) == 17
    assert sum(len(r["examples"]) for r in audits) == 21
    assert sum(len(r["axiom_names"]) for r in audits) == 37
    assert len(stages) + 2 * (len(stages + validation) + len(audits)) == 41
    previews = []
    preview_dir = HERE / "audit-contract-previews"
    preview_dir.mkdir(exist_ok=True)
    for audit in audits:
        lines = ["import " + name for name in audit["imports"]]
        lines += ["", "/-! Exact Group512 " + audit["id"] + " public type and axiom contracts. -/", ""]
        lines += ["example : " + x["type"] + " := " + x["term"] for x in audit["examples"]] + [""]
        for name in audit["axiom_names"]:
            lines += ["#check " + name, "#print axioms " + name]
        preview = ("\n".join(lines) + "\n").encode()
        (preview_dir / (audit["module"] + ".lean")).write_bytes(preview)
        previews.append({"id": audit["id"], "module": audit["module"], **fp(preview),
                         "literal_examples": len(audit["examples"]), "named_reports": len(audit["axiom_names"])})

    lint_raw = (GATE / "current-lint/review.json").read_bytes()
    assert lint_raw == (GROUP / "source-review/current-lint/review.json").read_bytes()
    assert fp(lint_raw)["sha256"] == "fa13fd0c86b48adaaa9fd4846ae65e7922405b52b22aa3b2080a3b83981f9ad6"
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and lint["upstream_pin"] == PIN
    trusted_map = {r["path"]: r for r in trusted}
    for row in lint["inputs"]:
        assert row == {"path": row["path"], **pin(trusted_map[row["path"]])}
    for actual, stage in zip(lint["stages"], stages):
        assert actual["id"] == stage["id"] and actual["source"] == pin(stage)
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
    tests = json.loads((GATE / "import-closure-tests.json").read_bytes())
    assert tests["test_count"] == len(tests["tests"]) == 14
    assert tests["driver_sha256"] == EXPECTED["check.py"] and tests["request_sha256"] == EXPECTED["request.json"]
    contracts = json.loads((GATE / "source-contract-review.json").read_bytes())
    assert contracts["source_count"] == len(contracts["sources"]) == 12
    for record, stage in zip(contracts["sources"], stages + validation):
        assert record["id"] == stage["id"] and record["path"] == stage["source_path"] and pin(record) == pin(stage)

    workflow_text = baseline["e107-packet-group256-8738.yml"].decode().replace("Group256", "Group512").replace("group256", "group512")
    workflow_text = workflow_text.replace(PREFIX + "/gate/rebound", PREFIX + "/gate")
    live = ".github/workflows/e107-packet-group512-8738.yml"
    start, end = workflow_text.index("    paths:\n"), workflow_text.index("permissions:\n")
    trigger_paths = [PREFIX + "/gate/check.py", PREFIX + "/gate/request.json", live] + [r["source_path"] for r in stages + validation]
    workflow_text = workflow_text[:start] + "    paths:\n" + "".join("      - '" + p + "'\n" for p in trigger_paths) + workflow_text[end:]
    start = workflow_text.index("          sparse-checkout: |\n")
    end = workflow_text.index("      - name: Preserve the actual workflow", start)
    checkout_paths = [PREFIX + "/gate/", stages[0]["source_path"], "lemmas/E107Session8738/PacketGroups/Group512/", live]
    workflow_text = workflow_text[:start] + "          sparse-checkout: |\n" + "".join("            /" + p + "\n" for p in checkout_paths) + workflow_text[end:]
    assert workflow_text.encode() == raw["e107-packet-group512-8738.yml"]
    workflow = yaml.load(workflow_text, Loader=yaml.BaseLoader)
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["jobs"]["canonical"]["timeout-minutes"] == "335"
    assert workflow["on"]["push"]["paths"] == trigger_paths
    assert re.findall(r"uses: (\S+)", workflow_text) == re.findall(r"uses: (\S+)", baseline["e107-packet-group256-8738.yml"].decode())
    assert "persist-credentials: false" in workflow_text and "if: always()" in workflow_text
    assert "sudo fallocate -l 16G" in workflow_text and "retention-days: 30" in workflow_text
    assert request["workflow_path"] == live

    # Preserve the reviewed disabled bytes; prospective enablement is the sole Boolean edit.
    (HERE / "reviewed-disabled-request.json").write_bytes(raw["request.json"])
    (HERE / "reviewed-disabled-staging-manifest.json").write_bytes(raw["staging-manifest.json"])
    assert raw["request.json"].count(b'"enabled": false') == 1
    enabled = raw["request.json"].replace(b'"enabled": false', b'"enabled": true', 1)
    enabled_obj = copy.deepcopy(request)
    enabled_obj["enabled"] = True
    assert json.loads(enabled) == enabled_obj
    assert fp(enabled) == {"bytes": 81196, "sha256": "99416af68c43390171f062a43139cf3a7a2b5243fb3c3d0efc6a50394f80a416",
                           "git_blob": "db21958091eaa38b78b9e42b8962552752b5e981"}
    report = {
        "status": "INDEPENDENT_EXACT_GATE_REVIEW_PASS_LEAN_AND_CI_NOT_EXECUTED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "claim_commit": CLAIM, "source_checkpoint": SOURCE, "baseline_activation": BASE,
        "pinned_files": {name: fp(value) for name, value in raw.items()},
        "source_manifest": fp(manifest_raw), "independent_source_review": fp(source_review),
        "review_script": fp(Path(__file__).read_bytes()), "staged_files_authenticated": 35,
        "source_modules_authenticated_at_immutable_checkpoint": 12,
        "driver_reversible_substitution_families": 16, "all_17_helpers_byte_identical": True,
        "driver_need_predicate_count_unchanged": need_count(text),
        "lint_input_projection_fix": {"before_builder_sha256": fp(original_builder)["sha256"],
                                      "after_builder_sha256": fp(builder)["sha256"],
                                      "only_fix": "Compare path/bytes/SHA256/Git blob projection; preserve canonical module bindings separately.",
                                      "exact_inverse_passed": True},
        "upstream_pin": PIN, "current_comparison_commit": CURRENT,
        "all_109_trusted_bytes_and_complete_98_file_tools_tree_authenticated": True,
        "tools_tree": tools_tree, "runtime_execution_source_caps_and_axiom_controls_unchanged": True,
        "stock_hypothesis_counts": [4, 3, 4, 0, 0, 0, 0],
        "literal_reduction_contracts": expected_common,
        "independently_rendered_audit_contracts": previews,
        "inventories": {"stock_stages": 7, "source_modules": 12, "generated_audits": 5,
                        "strict_compiler_fresh_kernel_pairs": 17, "literal_types": 21,
                        "named_axiom_reports": 37, "positioned_messages": 74, "wrapped_commands": 41},
        "existing_14_bounded_ancestry_tests_authenticated_without_rerun": True,
        "static_lint": {**fp(lint_raw), "seven_raw_stream_pairs_reused_exactly": True, "rerun": False},
        "workflow_only_scope_paths_and_labels_changed": True,
        "workflow_actions_permissions_resources_timeouts_and_always_upload_unchanged": True,
        "unconditional_closure_target": QUADRANT + ".H1", "closed_interval": [512, 657],
        "other_quadrant_premises_not_discharged": [[657, 716], [716, 768]],
        "prospective_enabled_request": fp(enabled),
        "enablement_only_permitted_request_delta": {"enabled": {"from": False, "to": True}},
        "live_workflow_present_at_review": False, "gate_main_executed": False, "Lean_executed": False,
        "CI_executed_by_review": False, "group512_proved": False, "all_990_proved": False,
        "publication_performed": False,
        "next_step": "Under the parent authorization, prepare the exact reviewed enabled request and deterministic metadata, verify the delta, then steward atomically checkpoints the packet and activates the workflow. Bind real run IDs and authenticate its original artifact before claiming proof acceptance."}
    target = HERE / "review.json"
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "report": str(target.relative_to(REPO)), **fp(target.read_bytes()),
                      "prospective_enabled_request": fp(enabled)}))


if __name__ == "__main__":
    main()
