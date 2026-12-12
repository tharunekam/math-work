#!/usr/bin/env python3
"""Build only the inactive claimed Group163 gate; no Lean, Git mutation, or CI."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json
import re

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[5]
SESSION = "sess-20261211-2255-82f0"
CLAIM = "5fb47eb2eca1a9b7b8233eb8102524291afe6e02"
PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/group163"
LIVE = ".github/workflows/e107-packet-group163-82f0.yml"
BASE_CHECKPOINT = "3da5bdb2c33a4f55d8900728f133852e67f97c64"
BASE_ACTIVATION = "bab1919d990086cd091d1bc324facdd5980ed968"
SOURCE_CHECKPOINT = "212fd980a315c002ce69ff68e41ce13b5e395b74"
PINS = {
    "check.py": "650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee",
    "request.json": "bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b",
    "e107-packet-group366-82f0.yml": "b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b",
    "case255.request.json": "ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316",
    "source-bindings.json": "0df9f95604f5de37915ddba2ead81456657744ce6959e8107d7f63c4dfaf7ef1",
    "source-repair.reference.json": "1d31258853f782ba48e3a40c56e0d167fb09051e0ca184afd7fb43cdaec1530e",
    "case255.accepted-audit.reference.json": "d4fdb6669f15469693d07bec5094b5a2a02019ab4151c25926dd55a9637a0f0a",
}
SCOPE = (
    "Exact Group163 sibling completion: unchanged root, [0,256) quadrant and [163,256) intermediate "
    "reductions; isolated original leaves03/04/05 for [163,222), [222,255), [255,256); separate "
    "namespace-only validation copies and unconditional composition of the exact quadrant.H2. "
    "Only cases163 through255 close. The other quadrant premise [0,163), complete990 packet, "
    "registered H2 and publication remain outside this scope."
)
INVENTORIES = {"stock_checks": 6, "native_sources": 10, "generated_audits": 4,
               "strict_compiler_fresh_kernel_pairs": 14, "public_type_examples": 16,
               "ordered_native_axiom_reports": 28, "raw_commands_if_complete": 34}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def rel(path):
    return path.relative_to(REPO).as_posix()


def put(name, raw):
    (GATE / name).write_bytes(raw)


def helper_sources(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "main"}


def changed(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        out = []
        for key in a:
            if key not in b:
                out.append({"path": path + "/" + key, "removed": a[key]})
            else:
                out.extend(changed(a[key], b[key], path + "/" + key))
        for key in b:
            if key not in a:
                out.append({"path": path + "/" + key, "added": b[key]})
        return out
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [r for i, (x, y) in enumerate(zip(a, b)) for r in changed(x, y, path + "/" + str(i))]
    return [] if a == b else [{"path": path, "old": a, "new": b}]


def reverse_request_changes(new, changes):
    restored = copy.deepcopy(new)
    for change in reversed(changes):
        parts = change["path"].split("/")[1:]
        assert parts and all(parts)
        parent = restored
        for part in parts[:-1]:
            parent = parent[int(part)] if isinstance(parent, list) else parent[part]
        key = int(parts[-1]) if isinstance(parent, list) else parts[-1]
        if "added" in change:
            assert parent[key] == change["added"]
            del parent[key]
        else:
            assert "removed" not in change, "This bounded adaptation removes no old request keys"
            assert parent[key] == change["new"]
            parent[key] = copy.deepcopy(change["old"])
    return restored


def replacements(raw, items):
    text = raw.decode()
    changes = []
    for label, old, new in items:
        count = text.count(old)
        assert count > 0, (label, old)
        assert new not in text, (label, "new literal must be absent before replacement")
        changes.append({"label": label, "old": old, "new": new, "occurrences": count})
        text = text.replace(old, new)
    inverse = text
    for row in reversed(changes):
        assert inverse.count(row["new"]) == row["occurrences"]
        inverse = inverse.replace(row["new"], row["old"])
    assert inverse.encode() == raw
    return text.encode(), changes


def make_driver(raw):
    driver, changes = replacements(raw, [
        ("group display and module namespace", "Group366", "Group163"),
        ("group schema and receipt keys", "group366", "group163"),
        ("first original leaf stage", "leaf10", "leaf03"),
        ("second original leaf stage", "leaf11", "leaf04"),
        ("third original leaf and explicit canonical seed", "leaf12", "leaf05"),
        ("first wrapper and validation name", "Leaf10", "Leaf03"),
        ("second wrapper and validation name", "Leaf11", "Leaf04"),
        ("third wrapper and validation name", "Leaf12", "Leaf05"),
        ("first validation inventory id", "wrapper10", "wrapper03"),
        ("second validation inventory id", "wrapper11", "wrapper04"),
        ("third validation inventory id", "wrapper12", "wrapper05"),
        ("exact accepted quadrant hypothesis inventory", "[4, 4, 3, 0, 0, 0]", "[4, 2, 3, 0, 0, 0]"),
        ("exact completed-case result label", "cases366 through375", "cases163 through255"),
    ])
    old_helpers = helper_sources(raw.decode())
    new_helpers = helper_sources(driver.decode())
    assert len(old_helpers) == len(new_helpers) == 17
    assert old_helpers == new_helpers
    assert "candidate_ancestors" in old_helpers
    compile(driver, "Group163.check.py", "exec")
    return driver, changes, old_helpers


def make_workflow(raw):
    return replacements(raw, [
        ("workflow group label and owned source directory", "Group366", "Group163"),
        ("workflow route artifact and disposable resource labels", "group366", "group163"),
        ("read-only accepted prerequisite directory", "Case373", "Case255"),
        ("first original and validation source path", "Leaf10", "Leaf03"),
        ("second original and validation source path", "Leaf11", "Leaf04"),
        ("third read-only validation source path", "Leaf12", "Leaf05"),
    ])


def closure_tests(driver, request):
    tree = ast.parse(driver.decode())
    selected = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in {"need", "candidate_ancestors"}]
    assert len(selected) == 2
    environment = {}
    exec(compile(ast.Module(body=selected, type_ignores=[]), "bounded-ancestor-helper-only", "exec"), environment)
    function = environment["candidate_ancestors"]
    stages = request["stages"]
    canonical = {r["module"] for r in request["canonical"]}
    cases = []
    for i, row in enumerate(stages):
        result = function(row, stages[:i + 1], canonical)
        expected = stages[:min(i, 3)]
        assert [r["module"] for r in result] == [r["module"] for r in expected]
        cases.append({"case": "actual-" + row["id"], "ancestor_ids": [r["id"] for r in result], "pass": True})

    def rejected(name, row, introduced):
        try:
            function(row, introduced, canonical)
        except ValueError:
            cases.append({"case": name, "pass": True})
        else:
            raise AssertionError("Expected rejection: " + name)

    bad = copy.deepcopy(stages[-1]); bad["imports"] = ["Unknown.Unbound"]
    rejected("unknown-import", bad, stages[:-1] + [bad])
    bad = copy.deepcopy(stages[0]); bad["imports"] = [stages[1]["module"]]
    rejected("not-yet-introduced-ancestor", bad, [bad])
    loop = copy.deepcopy(stages[:3]); loop[0]["imports"] = [loop[2]["module"]]
    rejected("candidate-cycle", loop[-1], loop)
    bad = copy.deepcopy(stages[-1]); bad["imports"] = [stages[-2]["module"]]
    rejected("sibling-proof-as-ancestor", bad, stages[:-1] + [bad])
    rejected("duplicate-introduced-module", stages[-1], stages + [stages[0]])
    unrelated = copy.deepcopy(stages[0]); unrelated["module"] = "Unrelated.Reduction"
    actual = function(stages[-1], stages[:3] + [unrelated, stages[-1]], canonical)
    assert [r["module"] for r in actual] == [r["module"] for r in stages[:3]]
    cases.append({"case": "unrelated-earlier-reduction-excluded", "pass": True})
    return {"status": "PASS_PURE_PYTHON_IMPORT_CLOSURE_ONLY", "tests": cases, "test_count": len(cases),
            "executed_driver_main": False, "executed_Lean_or_CI": False}


def source_contracts(request, repair, case255):
    records = []
    for row in request["stages"]:
        raw = (REPO / row["source_path"]).read_bytes()
        assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        text = raw.decode()
        assert re.findall(r"^import (\S+)\s*$", text, re.M) == row["imports"]
        if row["expected"]["type"] == "reduction":
            expected = "theorem main : " + " → ".join("H" + str(i) for i in range(1, row["hypothesis_count"] + 1)) + " → " + row["expected"]["target"] + " := by"
            declarations = re.findall(r"^theorem main : [\s\S]*? := by", text, re.M)
            assert len(declarations) == 1
            declaration = declarations[0]
            assert " ".join(declaration.split()) == expected
        else:
            declaration = "theorem OMA.solution : " + row["expected"]["target"] + " := by"
        assert text.count(declaration) == 1
        records.append({"id": row["id"], "path": row["source_path"], **fp(raw),
                        "imports": row["imports"], "exact_public_declaration": declaration})
    for row in request["validation_sources"]:
        raw = (REPO / row["source_path"]).read_bytes(); text = raw.decode()
        assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert re.findall(r"^import (\S+)\s*$", text, re.M) == row["imports"]
        if row["id"] == "close_group":
            namespace, short_name = row["theorem"].rsplit(".", 1)
            declaration = "theorem " + short_name + " : " + row["target"] + " :="
            assert text.count(declaration) == 1
            assert text.count("namespace " + namespace + "\n") == 1
            assert text.endswith("\nend " + namespace + "\n")
            exact_term = declaration + "\n  " + repair["closure"]["reducer"] + "\n    " + "\n    ".join(repair["closure"]["arguments"])
            assert text.count(exact_term) == 1
            assert all(text.count(a) == 1 for a in repair["closure"]["arguments"])
        else:
            declaration = "theorem OMA.solution : " + row["target"] + " := by"
            assert text.count(declaration) == 1
            assert text.count("namespace " + row["namespace"] + "\n") == 1
            assert text.endswith("\nend " + row["namespace"] + "\n")
        records.append({"id": row["id"], "path": row["source_path"], **fp(raw),
                        "imports": row["imports"], "exact_public_declaration": declaration,
                        "qualified_export": row["theorem"]})
    assert request["stages"][:3] == case255["stages"][:3]
    assert {k: v for k, v in request["stages"][-1].items() if k != "id"} == {k: v for k, v in case255["stages"][-1].items() if k != "id"}
    return {"status": "STATIC_SOURCE_CONTRACT_AND_EXACT_PREREQUISITE_BINDINGS_ONLY", "sources": records,
            "source_count": len(records), "accepted_case255_sources_unchanged": 4,
            "stock_leaf_modules_isolated_by_three_separate_audits": True,
            "combined_audit_imports_only_close_group_and_transitively_unique_wrappers": True,
            "native_seed_stock_stage": request["native_seed_stock_stage"],
            "new_Lean_or_CI_execution": False}


def main():
    assert SOURCE_CHECKPOINT is not None and re.fullmatch(r"[0-9a-f]{40}", SOURCE_CHECKPOINT), "Bind the native-readback source milestone before freezing"
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    for name, raw in baseline.items():
        assert fp(raw)["sha256"] == PINS[name]
    old = json.loads(baseline["request.json"])
    case255 = json.loads(baseline["case255.request.json"])
    assert enc(old) == baseline["request.json"] and enc(case255) == baseline["case255.request.json"]
    repair = json.loads(baseline["source-repair.reference.json"])
    assert repair["claim_commit"] == CLAIM and repair["session_id"] == SESSION
    actual_repair_path = REPO / PREFIX / "source-repair/repair.json"
    assert actual_repair_path.read_bytes() == baseline["source-repair.reference.json"]
    source_rows = {r["id"]: r for r in json.loads(baseline["source-bindings.json"])["files"]}
    for row in repair["read_only_prerequisites"] + repair["written_sources"]:
        assert fp((REPO / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    accepted = json.loads(baseline["case255.accepted-audit.reference.json"])
    assert accepted["complete"] and accepted["external_artifact_authenticated"] and accepted["failure"] is None
    assert accepted["stock_sequence_accepted"] and accepted["strict_native_sequence_accepted"]
    assert accepted["run_id"] == 48941261611 and accepted["head_sha"] == "e18f03d7f0dd441784fff76e864e0a0c4126fc1f"
    assert accepted["stock_stages"] == 4 and accepted["strict_compiler_passes"] == accepted["independent_kernel_passes"] == 5
    assert accepted["exact_type_checks"] == 4 and len(accepted["public_axiom_reports"]) == 8
    assert all(set(a["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for a in accepted["public_axiom_reports"])
    assert [r["sha256"] for r in case255["stages"]] == [accepted["source_sha256"][k] for k in ("root", "quadrant", "intermediate", "leaf")]
    stages = copy.deepcopy(case255["stages"][:3])
    for row in repair["repairs"]:
        original = source_rows[row["id"]]
        raw = (REPO / row["owned_path"]).read_bytes()
        assert fp(raw) == row["owned"] and raw.count(b"/-!") == 1
        assert fp(raw.replace(b"/-!", b"/-", 1)) == row["original"]
        expected = copy.deepcopy(case255["stages"][3]["expected"])
        expected.update(problem=original["path"].split("/", 1)[1][:-5], imports=original["imports"][0], target=original["target"])
        stages.append({"id": row["id"], "path": original["path"], "source_path": row["owned_path"], **row["owned"],
                       "module": "E107Group163OriginalLeaf" + row["id"][4:] + "_82f0",
                       "imports": original["imports"], "hypothesis_count": 0, "expected": expected})
    leaf05 = copy.deepcopy(case255["stages"][3]); leaf05["id"] = "leaf05"; stages.append(leaf05)
    validation = []
    for row in repair["wrappers"]:
        raw = (REPO / row["path"]).read_bytes()
        original = (REPO / row["source_path"]).read_bytes()
        at = row["namespace_insertion_offset"]
        assert raw == original[:at] + row["inserted_prefix"].encode() + original[at:] + row["appended_suffix"].encode()
        assert fp(raw) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert len(raw) - len(original) == 64
        validation.append({"id": row["id"], "source_path": row["path"], **fp(raw),
                           "module": row["module"], "imports": row["imports"], "theorem": row["theorem"],
                           "target": row["target"], "namespace": row["namespace"],
                           "original_stock_stage": "leaf" + row["id"][7:]})
    close = repair["closure"]
    validation.append({"id": "close_group", "source_path": close["path"],
                       **{k: close[k] for k in ("bytes", "sha256", "git_blob")},
                       "module": close["module"], "imports": close["imports"], "theorem": close["theorem"],
                       "target": close["target"], "hypothesis_count": 0})
    audits = []
    for leaf in stages[3:]:
        audits.append({"id": leaf["id"], "module": "E107Group163OriginalAudit" + leaf["id"][4:] + "_82f0",
                       "imports": [leaf["module"]],
                       "examples": copy.deepcopy(case255["audit"]["examples"][:3]) + [
                           {"type": leaf["expected"]["target"], "term": "OMA.solution"}],
                       "axiom_names": copy.deepcopy(case255["audit"]["axiom_names"][:7]) + ["OMA.solution"]})
    audits.append({"id": "combined", "module": "E107Group163CombinedAudit82f0", "imports": [close["module"]],
                   "examples": [{"type": r["target"], "term": r["theorem"]} for r in validation],
                   "axiom_names": [r["theorem"] for r in validation]})
    request = copy.deepcopy(old)
    request.update(schema="e107-group163-stock-native-v1", claim_commit=CLAIM, scope=SCOPE, workflow_path=LIVE,
                   stages=stages, validation_sources=validation, audits=audits,
                   native_seed_stock_stage="leaf05", proof_source_cap_bytes=524288)
    request["provenance"]["group163"] = {
        "session": SESSION, "claim_commit": CLAIM, "baseline_group366_checkpoint": BASE_CHECKPOINT,
        "baseline_group366_activation": BASE_ACTIVATION, "reviewed_source_checkpoint": SOURCE_CHECKPOINT,
        "baseline_group366_driver_sha256": PINS["check.py"], "baseline_group366_request_sha256": PINS["request.json"],
        "baseline_group366_workflow_sha256": PINS["e107-packet-group366-82f0.yml"],
        "source_repair_manifest_sha256": PINS["source-repair.reference.json"],
        "group366_run": 48946068089, "group366_gates_must_be_authenticated_before_activation": True,
        "group366_acceptance_claimed_by_this_request": False,
        "case255_acceptance": {"status": "AUTHENTICATED_PASS", "run_id": accepted["run_id"],
            "activation": accepted["head_sha"], "audit_sha256": PINS["case255.accepted-audit.reference.json"],
            "stock_checks": 4, "strict_compiler_fresh_kernel_pairs": 5,
            "public_type_examples": 4, "ordered_axiom_reports": 8},
        "read_only_prerequisites": repair["read_only_prerequisites"],
        "full_packet_original_owner": "sess-20261211-2304-n2xr",
        "original_source_commit": "b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
        "original_leaf_ranges": [[163, 222], [222, 255], [255, 256]], "closed_range": [163, 256],
        "original_source_changes": "Only one ! in each existing leaf03/leaf04 leading credit block; accepted leaf05 and all common Case255 prerequisites are read-only.",
        "validation_source_changes": "Exactly64 bytes of namespace delimiters after the preserved module doc and at EOF per wrapper; original proof/data/credit bytes remain exact.",
        "closure": "The original reducer02.main receives exactly the three unique wrapper solutions; target is unconditional original quadrant00.H2 only.",
        "inventories": INVENTORIES,
        "complete_990_scope_claimed": False, "registered_H2_proved": False, "publication_scope_claimed": False,
    }
    for key in ["enabled", "session", "upstream", "runtime", "canonical", "execution", "proof_source_cap_bytes"]:
        assert request[key] == old[key]
    for key in ["enabled", "session", "upstream", "runtime", "canonical", "execution"]:
        assert request[key] == case255[key]
    for key, value in old["provenance"].items():
        assert request["provenance"][key] == value
    assert stages[:3] == case255["stages"][:3]
    assert {k: v for k, v in leaf05.items() if k != "id"} == {k: v for k, v in case255["stages"][3].items() if k != "id"}
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf03", "leaf04", "leaf05"]
    assert [r["hypothesis_count"] for r in stages] == [4, 2, 3, 0, 0, 0]
    assert len(request["upstream"]["trusted_files"]) == 98 and len(request["canonical"]) == 6
    assert len(stages + validation) == 10 and all(r["bytes"] <= 524288 for r in stages + validation)
    assert sum(len(a["examples"]) for a in audits) == 16 and sum(len(a["axiom_names"]) for a in audits) == 28
    assert not (REPO / LIVE).exists(), "Live workflow must remain absent during draft construction"
    driver, driver_diff, helpers = make_driver(baseline["check.py"])
    workflow, workflow_diff = make_workflow(baseline["e107-packet-group366-82f0.yml"])
    tests = closure_tests(driver, request)
    contracts = source_contracts(request, repair, case255)
    request_bytes = enc(request)
    request_changes = changed(old, request)
    assert enc(reverse_request_changes(request, request_changes)) == baseline["request.json"]
    put("check.py", driver); put("request.json", request_bytes); put("e107-packet-group163-82f0.yml", workflow)
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_bytes)["sha256"],
                 helper_sha256=hashlib.sha256(helpers["candidate_ancestors"].encode()).hexdigest())
    put("import-closure-tests.json", enc(tests)); put("source-contract-review.json", enc(contracts))
    report = {
        "session": SESSION, "claim_commit": CLAIM, "status": "INACTIVE_GROUP163_GATE_FOR_INDEPENDENT_REVIEW",
        "baseline_checkpoint": BASE_CHECKPOINT, "baseline_activation": BASE_ACTIVATION,
        "reviewed_source_checkpoint": SOURCE_CHECKPOINT,
        "baseline_files": [{"path": rel(GATE / "baseline" / n), **fp(b)} for n, b in baseline.items()],
        "driver": {"path": rel(GATE / "check.py"), **fp(driver), "exact_changes": driver_diff,
                   "inverse_restores_group366": True, "python_ast_parsed": True,
                   "all17_existing_helper_bodies_byte_identical": [
                       {"name": n, "sha256": hashlib.sha256(s.encode()).hexdigest()} for n, s in sorted(helpers.items())],
                   "candidate_ancestors_unchanged": True},
        "workflow": {"draft_path": rel(GATE / "e107-packet-group163-82f0.yml"), **fp(workflow),
                     "intended_live_path": LIVE, "live_path_absent": True, "inverse_restores_group366": True,
                     "exact_changes": workflow_diff, "resources_actions_permissions_timeouts_and_always_upload_unchanged": True},
        "request": {"path": rel(GATE / "request.json"), **fp(request_bytes), "json_diff": request_changes,
                    "inverse_json_diff_restores_exact_group366_request_bytes": True,
                    "unchanged_blocks": ["enabled", "session", "upstream", "runtime", "canonical", "execution", "proof_source_cap_bytes"],
                    "four_accepted_case255_source_bindings_unchanged": True, "historical_provenance_preserved": True},
        "source_repair_manifest": {"path": rel(actual_repair_path), **fp(actual_repair_path.read_bytes())},
        "import_closure_tests": {"path": rel(GATE / "import-closure-tests.json"), **fp((GATE / "import-closure-tests.json").read_bytes())},
        "source_contract_review": {"path": rel(GATE / "source-contract-review.json"), **fp((GATE / "source-contract-review.json").read_bytes())},
        "inventories": INVENTORIES, "original_hypothesis_counts": [4, 2, 3, 0, 0, 0],
        "canonical_ancestors": 6, "trusted_upstream_files": 98,
        "source_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"]} for r in stages + validation],
        "audit_dag": [{"id": a["id"], "module": a["module"], "imports": a["imports"],
                       "examples": len(a["examples"]), "axiom_reports": len(a["axiom_names"])} for a in audits],
        "only_closed_scope": [163, 256], "remaining_quadrant_premise": [0, 163],
        "registered_H2_proved": False, "all_990_proved": False,
        "new_Lean_execution": False, "new_CI_run": None, "publication_performed": False,
        "activation_prerequisites": ["Authenticated Group36648946068089 PASS", "Independent source/gate/reader reviews",
                                     "Coordinator immutable source/gate native readback and explicit activation"],
    }
    put("adaptation-review.json", enc(report))
    diff = []
    for old_name, new_name, raw in [("check.py", "check.py", driver), ("request.json", "request.json", request_bytes),
                                   ("e107-packet-group366-82f0.yml", "e107-packet-group163-82f0.yml", workflow)]:
        diff.extend(difflib.unified_diff(baseline[old_name].decode().splitlines(True), raw.decode().splitlines(True),
                                       fromfile="baseline/" + old_name, tofile=new_name))
    put("adaptation.patch", "".join(diff).encode())
    files = ["baseline/" + name for name in PINS] + ["check.py", "request.json", "e107-packet-group163-82f0.yml",
             "import-closure-tests.json", "source-contract-review.json", "adaptation-review.json", "adaptation.patch", "build_group163_gate.py", "README.md"]
    put("staging-manifest.json", enc({"session": SESSION, "claim_commit": CLAIM,
        "reviewed_source_checkpoint": SOURCE_CHECKPOINT, "status": "INACTIVE_UNCOMPILED_BOUNDED_GROUP163_GATE",
        "files": [{"path": rel(GATE / name), **fp((GATE / name).read_bytes())} for name in files],
        "bound_stock_sources": stages, "bound_native_only_sources": validation,
        "live_workflow_included": False, "activation_owner": "/root/lean_runtime"}))
    print(json.dumps({"driver": fp(driver), "request": fp(request_bytes), "workflow": fp(workflow),
                      "review": fp((GATE / "adaptation-review.json").read_bytes()),
                      "manifest": fp((GATE / "staging-manifest.json").read_bytes()), "file_count": len(files),
                      "existing_helpers_preserved": len(helpers), "bounded_closure_tests": tests["test_count"],
                      "source_contract_count": contracts["source_count"], "new_Lean_or_CI_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
