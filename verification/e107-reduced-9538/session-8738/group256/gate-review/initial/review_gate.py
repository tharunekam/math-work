#!/usr/bin/env python3
"""Independent static review of the frozen inactive Group256 gate, not a Lean run."""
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
PIN = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
SOURCE_COMMIT = "b5012b2d734fa405d1414527f566b47cf9d79d0d"
EXPECTED = {
    "check.py": "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66",
    "request.json": "2a71852df24b3664fff4ded30761496578770e46a4ec32bdedd23e90fe1dc874",
    "e107-packet-group256-8738.yml": "3a73815c9b94f65e9b8acc926e52943709628a2c5d044751e5fc8204d2beda26",
    "staging-manifest.json": "0961bf5ae404b996ca490169dda858998e38f4c65bc3a70a0c34e8432475f317"}
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
QUADRANT = ROOT + "_H2_R2"
INTERMEDIATE = QUADRANT + "_H1_R1"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def from_git(repo, ref, path):
    return git(repo, "show", ref + ":" + path)


def check_identity(raw, row):
    assert identity(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def functions(text):
    parsed = ast.parse(text)
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(parsed)
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "main"}


def module(namespace):
    assert namespace.startswith("OMA.R_")
    return namespace.replace("OMA.", "OMAReductions.", 1)


def root_contract(namespace, target):
    return " → ".join([namespace + ".H" + str(i) for i in range(1, 5)] + [target])


def main():
    pins = {}
    for name, expected in EXPECTED.items():
        raw = (GATE / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == expected
        pins[name] = identity(raw)
    staged = json.loads((GATE / "staging-manifest.json").read_bytes())
    for row in staged["files"]:
        check_identity((REPO / row["path"]).read_bytes(), row)
    assert len(staged["files"]) == 14
    assert staged["source_checkpoint"] == SOURCE_COMMIT
    assert staged["live_workflow_included"] is False

    request = json.loads((GATE / "request.json").read_bytes())
    baseline = json.loads((GATE / "baseline/request.json").read_bytes())
    source_manifest_raw = (GROUP / "source-manifest.json").read_bytes()
    assert hashlib.sha256(source_manifest_raw).hexdigest() == "9650ad89c9497a6382507a70c84401a4b5da7e294ba06175668dfbd1c64d4fb6"
    source_manifest = json.loads(source_manifest_raw)
    historical_lint = json.loads((GROUP / "source-review/current-lint/review.json").read_bytes())
    assert request["enabled"] is False
    assert request["schema"] == "e107-group256-stock-native-v1"
    assert request["session"] == "sess-20261214-0409-8738"
    assert request["claim_commit"] == "8f83c5658fc8c767bd6a825dbb3789d22f36cd8c"
    assert request["upstream"]["commit"] == PIN
    for key in ("runtime", "canonical", "execution", "proof_source_cap_bytes"):
        assert request[key] == baseline[key], key
    assert request["proof_source_cap_bytes"] == 524288
    assert request["runtime"]["commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert request["runtime"]["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert request["runtime"]["lean_release"] == "4.33.1"

    tool_listing = git(OMA, "ls-tree", "-r", "-l", "-z", PIN, "--", "tools").split(b"\0")
    tools = {}
    for entry in tool_listing:
        if not entry:
            continue
        left, path = entry.split(b"\t", 1)
        mode, kind, blob, size = left.decode().split()
        assert kind == "blob" and mode in ("100644", "100755")
        tools[path.decode()] = {"git_blob": blob, "bytes": int(size)}
    assert len(tools) == 98
    assert git(OMA, "rev-parse", PIN + ":tools").decode().strip() == request["upstream"]["tools_tree"]
    data = {"data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"}
    trusted = request["upstream"]["trusted_files"]
    assert len(trusted) == len({r["path"] for r in trusted}) == 103
    assert {r["path"] for r in trusted} == set(tools) | data
    for row in trusted:
        if row["path"] in tools:
            assert {k: row[k] for k in ("git_blob", "bytes")} == tools[row["path"]]
        else:
            raw = from_git(OMA, PIN, row["path"])
            actual = identity(raw)
            assert all(actual[k] == row[k] for k in row if k != "path")
    for row in request["canonical"]:
        check_identity(from_git(OMA, PIN, row["path"]), row)
    assert len(request["canonical"]) == 6
    catalog = json.loads(from_git(OMA, PIN, "data/catalog.json"))
    assert catalog["meta"]["upstreamCommit"] == request["runtime"]["commit"]

    original_text = (GATE / "baseline/check.py").read_text()
    actual_text = (GATE / "check.py").read_text()
    adaptation = json.loads((GATE / "adaptation-review.json").read_bytes())
    edits = adaptation["driver"]["reversible_exact_changes"]
    assert len(edits) == 42
    reconstructed = original_text
    for edit in edits:
        assert reconstructed.count(edit["old"]) == edit["occurrences"]
        reconstructed = reconstructed.replace(edit["old"], edit["new"])
    assert reconstructed == actual_text
    restored = actual_text
    for edit in reversed(edits):
        assert restored.count(edit["new"]) == edit["occurrences"]
        restored = restored.replace(edit["new"], edit["old"])
    assert restored == original_text
    old_functions, new_functions = functions(original_text), functions(actual_text)
    assert set(old_functions) == set(new_functions) and len(new_functions) == 17
    unchanged = []
    for name in new_functions:
        if name == "candidate_ancestors":
            assert new_functions[name] == old_functions[name].replace("len(introduced) <= 6", "len(introduced) <= 7")
        else:
            assert new_functions[name] == old_functions[name], name
            unchanged.append(name)
    old_ast, new_ast = ast.parse(original_text), ast.parse(actual_text)
    for name in ("ALLOWED", "STRICT_FLAGS", "NAME"):
        def assigned(tree):
            return next(n for n in tree.body if isinstance(n, ast.Assign)
                        and any(isinstance(t, ast.Name) and t.id == name for t in n.targets))
        assert ast.dump(assigned(old_ast)) == ast.dump(assigned(new_ast))

    stages, validation, audits = request["stages"], request["validation_sources"], request["audits"]
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf06", "leaf07", "leaf08", "leaf09"]
    assert [r["hypothesis_count"] for r in stages] == [4, 4, 4, 0, 0, 0, 0]
    assert [r["expected"]["type"] for r in stages] == ["reduction"] * 3 + ["step"] * 4
    assert [r["id"] for r in validation] == ["wrapper06", "wrapper07", "wrapper08", "wrapper09", "close_group"]
    assert [r["id"] for r in audits] == ["leaf06", "leaf07", "leaf08", "leaf09", "combined"]
    original_pins = {r["path"]: r for r in source_manifest["written_sources"] + source_manifest["read_only_prerequisites"]}
    source_records = []
    for row in stages + validation:
        raw = (REPO / row["source_path"]).read_bytes()
        check_identity(raw, row)
        check_identity(raw, original_pins[row["source_path"]])
        assert raw == from_git(REPO, SOURCE_COMMIT, row["source_path"])
        assert re.findall(r"^import ([A-Za-z0-9_.]+)\s*$", raw.decode(), re.M) == row["imports"]
        source_records.append({"id": row["id"], "source_path": row["source_path"], **identity(raw)})
    assert [r["module"] for r in stages[:3]] == [module(ROOT), module(QUADRANT), module(INTERMEDIATE)]
    assert stages[1]["imports"] == [stages[0]["module"]]
    assert stages[2]["imports"] == [stages[1]["module"]]
    assert all(r["imports"] == [stages[2]["module"]] for r in stages[3:] + validation[:4])
    assert validation[4]["imports"] == [r["module"] for r in validation[:4]]
    assert validation[4]["target"] == QUADRANT + ".H1"
    for row, lint_row in zip(stages, historical_lint["stages"]):
        assert row["id"] == lint_row["id"] and row["path"] == lint_row["path"]
        for key, value in row["expected"].items():
            if key not in ("verdict", "reason"):
                assert lint_row["verdict"][key] == value, (row["id"], key)
        assert row["expected"]["verdict"] == "accepted"
        assert row["expected"]["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"

    common_examples = [
        {"type": root_contract(ROOT, "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"), "term": ROOT + ".main"},
        {"type": root_contract(QUADRANT, ROOT + ".H2"), "term": QUADRANT + ".main"},
        {"type": root_contract(INTERMEDIATE, QUADRANT + ".H1"), "term": INTERMEDIATE + ".main"}]
    public_names = [ROOT + suffix for suffix in (".main", ".refuted_iff_raw", ".trace_start", ".trace_extend", ".trace_finalize")]
    public_names += [QUADRANT + ".main", INTERMEDIATE + ".main", "OMA.solution"]
    for index, audit in enumerate(audits[:4], 1):
        assert audit["examples"] == common_examples + [{"type": INTERMEDIATE + ".H" + str(index), "term": "OMA.solution"}]
        assert audit["axiom_names"] == public_names
        assert audit["imports"] == [stages[index + 2]["module"]]
    combined = audits[-1]
    assert combined["imports"] == [validation[-1]["module"]]
    assert combined["examples"] == [{"type": row["target"], "term": row["theorem"]} for row in validation]
    assert combined["axiom_names"] == [row["theorem"] for row in validation]
    modules = {r["module"] for r in stages + validation + audits}
    assert len(stages) == 7 and len(stages + validation) == 12 and len(modules) == 17
    assert sum(len(a["examples"]) for a in audits) == 21
    assert sum(len(a["axiom_names"]) for a in audits) == 37
    assert request["native_seed_stock_stage"] == "leaf09"
    assert staged["bound_stock_sources"] == stages and staged["bound_validation_sources"] == validation

    # Execute only the two pure helper definitions; never driver main, Lean or CI.
    selected = [n for n in new_ast.body if isinstance(n, ast.FunctionDef)
                and n.name in ("need", "candidate_ancestors")]
    namespace = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "bounded_ancestry_review", "exec"), namespace)
    ancestors = namespace["candidate_ancestors"]
    canonical_modules = {r["module"] for r in request["canonical"]}
    result = ancestors(stages[-1], stages, canonical_modules)
    assert [r["id"] for r in result] == ["root", "quadrant", "intermediate"]
    extra = copy.deepcopy(stages[-1])
    extra["module"], extra["id"] = "ForbiddenEighthModule", "forbidden_eighth"
    try:
        ancestors(stages[-1], stages + [extra], canonical_modules)
    except ValueError as error:
        assert str(error) == "Duplicate or excessive introduced modules"
    else:
        raise AssertionError("Eighth introduced module was allowed")
    ancestry_tests = json.loads((GATE / "import-closure-tests.json").read_bytes())
    assert ancestry_tests["test_count"] == len(ancestry_tests["tests"]) == 14
    assert all(t["pass"] for t in ancestry_tests["tests"])
    assert ancestry_tests["driver_sha256"] == EXPECTED["check.py"]
    assert ancestry_tests["request_sha256"] == EXPECTED["request.json"]

    workflow_text = (GATE / "e107-packet-group256-8738.yml").read_text()
    old_workflow = yaml.safe_load((GATE / "baseline/e107-packet-group163-82f0.yml").read_text())
    workflow = yaml.safe_load(workflow_text)
    assert workflow["permissions"] == old_workflow["permissions"] == {"contents": "read"}
    old_job, job = old_workflow["jobs"]["canonical"], workflow["jobs"]["canonical"]
    for key in ("runs-on", "timeout-minutes"):
        assert job[key] == old_job[key]
    assert job["env"] == {**old_job["env"], "DRIVER": "verification/e107-reduced-9538/session-8738/group256/gate"}
    old_steps, steps = old_job["steps"], job["steps"]
    assert len(steps) == len(old_steps)
    for old, new in zip(old_steps, steps):
        if "uses" in old:
            assert new["uses"] == old["uses"]
        if old.get("with", {}).get("repository") == "google-deepmind/formal-conjectures":
            assert new == old
        if old.get("name") in ("Install exact official Lean", "Restore genuine pinned package cache"):
            assert new == old
        if "persist-credentials" in old.get("with", {}):
            assert new["with"]["persist-credentials"] is False
    assert steps[0]["run"] == old_steps[0]["run"].replace("group163-82f0", "group256-8738")
    assert steps[-1]["if"] == old_steps[-1]["if"] == "always()"
    for key in ("retention-days", "if-no-files-found"):
        assert steps[-1]["with"][key] == old_steps[-1]["with"][key]
    assert all(word not in workflow_text for word in ("contents: write", "secrets.", "workflow_dispatch", "pull_request_target"))
    assert workflow[True]["push"]["branches"] == old_workflow[True]["push"]["branches"]
    expected_triggers = ["verification/e107-reduced-9538/session-8738/group256/gate/check.py",
                         "verification/e107-reduced-9538/session-8738/group256/gate/request.json",
                         request["workflow_path"]] + [r["source_path"] for r in stages + validation]
    assert workflow[True]["push"]["paths"] == expected_triggers
    assert not (REPO / request["workflow_path"]).exists()
    assert request["pending_root_prerequisite"]["activation_allowed"] is False
    assert request["pending_root_prerequisite"]["replacement_source_not_yet_bound"] is True
    assert request["pending_root_prerequisite"]["repair_owner"] == "sess-20261214-0409-8f15"
    assert historical_lint["status"] == "CURRENT_STATIC_LINT_FAILED"
    assert historical_lint["stages"][0]["verdict"]["errors"] == ["more than 300 local definitions in a reduction"]
    assert all(r["verdict"]["ok"] for r in historical_lint["stages"][1:])

    report = {
        "status": "INACTIVE_GATE_STATIC_REVIEW_PASS_ROOT_REBIND_REQUIRED",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "files": pins, "review_script": identity(Path(__file__).read_bytes()),
        "staging_manifest_indexed_files_authenticated": 14,
        "source_checkpoint": SOURCE_COMMIT, "source_bindings": source_records,
        "upstream_pin": PIN, "complete_tools_tree": request["upstream"]["tools_tree"],
        "upstream_input_counts": {"tools": 98, "data": 5, "canonical_ancestors": 6, "total": 109},
        "canonical_sources_runtime_lock_executables_and_policy_unchanged": True,
        "exact_reversible_driver_substitutions": 42,
        "unchanged_helper_functions": sorted(unchanged),
        "only_changed_helper": {"name": "candidate_ancestors", "old_maximum": 6, "new_maximum": 7},
        "independent_bounded_tests": ["actual seventh leaf has only root/quadrant/intermediate ancestors",
                                      "eighth distinct introduced module rejected"],
        "engineer_fourteen_test_receipt_authenticated": True,
        "all_literal_type_and_ordered_axiom_contracts_independently_reconstructed": True,
        "inventories": {"stock_checks": 7, "source_modules": 12, "generated_audits": 5,
                        "strict_compiler_fresh_kernel_pairs": 17, "literal_type_examples": 21,
                        "named_axiom_reports": 37, "expected_information_messages": 74, "commands": 41},
        "workflow_read_only_permissions_pinned_actions_and_resource_controls_preserved": True,
        "stock_lint_and_guard_axiom_checks_strict_native_freshness_and_kernel_checks_preserved": True,
        "pending_root_prerequisite": request["pending_root_prerequisite"],
        "request_enabled": False, "live_workflow_absent": True,
        "driver_main_executed": False, "lean_executed": False, "CI_executed": False,
        "new_acceptance_claimed": False, "publication_performed": False,
        "activation_ready": False,
        "next_review_required": "Bind the independently reviewed immutable peer Root source, update its pin and relevant source/workflow manifests, re-run current static lint, and review/read back the exact enabled gate. The unchanged stock-root stage must then verify that candidate first.",
        "scope_limit": "Only original cases [256,366); no root theorem or all-990 claim."}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes()), "activation_ready": False}, indent=2))


if __name__ == "__main__":
    main()
