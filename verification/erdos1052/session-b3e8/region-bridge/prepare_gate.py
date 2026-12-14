#!/usr/bin/env python3
"""Prepare a reviewable derivative of the actually accepted conditional gate.

No Lean invocation, Git ref update, workflow dispatch, or row computation occurs.
"""

import ast
import copy
import difflib
import hashlib
import json
import re
import shutil
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
BASE = ROOT / "h3-work/prefix-actual-review-b3e8/base/text"
OLD = (BASE / "check.py").read_text()
OLD_MANIFEST = json.loads((BASE / "gate-manifest.json").read_text())
GUARD = json.loads((HERE / "guard-source.json").read_text())
PACKAGE = "verification/erdos1052/session-b3e8/region-bridge"
WORKFLOW = ".github/workflows/e1052-region-bridge-b3e8.yml"
COMPILE = ["H3ConditionalSuffixB3e8", "RegionBridgeB3e8", "RegionBridgeTypeGuardB3e8"]


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def info(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def function(source, name):
    tree = ast.parse(source)
    node = next(x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == name)
    return ast.get_source_segment(source, node)


def replace_function(source, name, replacement):
    original = function(source, name)
    need(source.count(original) == 1, "ambiguous function replacement: " + name)
    return source.replace(original, replacement.rstrip(), 1)


SOURCE = r'''def source():
    RESULT.mkdir(exist_ok=True)
    need(MANIFEST["schema"] == "e1052-region-bridge-gate-v1", "gate schema")
    need(MANIFEST["session_id"] == SESSION, "session")
    need(MANIFEST["repository"] == "tharunekam/math-work" and
         os.environ.get("GITHUB_REPOSITORY") == MANIFEST["repository"], "event repository")
    need(MANIFEST["branch"] == "swarm/problem-Erdos1052.erdos_1052" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + MANIFEST["branch"], "event branch")
    need(PACKAGE == HARNESS / MANIFEST["package_path"], "package location")
    head = git(HARNESS, "rev-parse", "HEAD")
    need(head == os.environ.get("GITHUB_SHA"), "exact event commit")
    need(git(VERIFIED_PREFIX, "rev-parse", "HEAD") == MANIFEST["verified_prefix_commit"],
         "previously verified prefix commit")
    need(git(UPSTREAM, "rev-parse", "HEAD") == MANIFEST["upstream_commit"], "upstream commit")
    need(git(FORMAL, "rev-parse", "HEAD") == MANIFEST["formal_commit"], "formal-conjectures commit")
    owned = [PACKAGE / name for name in MANIFEST["package_files"]]
    owned += [PACKAGE / "gate-manifest.json", HARNESS / MANIFEST["workflow_path"]]
    for path in owned:
        need(path.is_file() and not path.is_symlink(), "regular event input")
        relative = str(path.relative_to(HARNESS))
        need(git_blob(path) == git(HARNESS, "rev-parse", "HEAD:" + relative),
             "modified checkout: " + relative)
    files = {name: bound(PACKAGE / name, binding)
             for name, binding in MANIFEST["package_files"].items()}
    need(sha(HARNESS / MANIFEST["workflow_path"]) == MANIFEST["workflow_sha256"], "workflow bytes")
    need(MANIFEST["compile_order"] == COMPILE_ORDER, "exact compile order")
    for module in COMPILE_ORDER:
        content = (PACKAGE / (module + ".lean")).read_text()
        need(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", content),
             "proof escape: " + module)
        need(not re.search(r"(?m)^\s*(?:opaque|macro|elab|run_cmd|initialize)\b", content),
             "unreviewed extension: " + module)
        need(not re.search(r"\bOMA\.solution\b", content), "unexpected complete-solution declaration")
    prefix = VERIFIED_PREFIX / MANIFEST["verified_prefix_path"]
    prefix_record = bound(prefix, MANIFEST["package_files"]["H3ConditionalSuffixB3e8.lean"])
    need(prefix.read_bytes() == (PACKAGE / "H3ConditionalSuffixB3e8.lean").read_bytes(),
         "package prefix differs from previously verified immutable source")
    canonical = []
    for binding in MANIFEST["upstream_inputs"]:
        path = UPSTREAM / binding["path"]
        need(path.is_file() and not path.is_symlink(), "canonical source missing")
        need(git_blob(path) == binding["git_blob"], "canonical source bytes: " + binding["path"])
        canonical.append({"repository_path": binding["path"],
                          "git_blob": binding["git_blob"], **record(path)})
    catalog = json.loads((UPSTREAM / "data/catalog.json").read_text())
    need(catalog["meta"]["upstreamCommit"] == MANIFEST["formal_commit"], "catalog toolchain pin")
    canonical_parent = UPSTREAM / MANIFEST["canonical_parent_path"]
    parent_record = bound(canonical_parent, MANIFEST["canonical_parent_binding"])
    generated = RESULT / "generated"
    need(not generated.exists() and not MODULES.exists(), "fresh generated/module directories required")
    generated.mkdir()
    generated_guard = generated / "RegionBridgeTypeGuardB3e8.lean"
    generated_manifest = generated / "guard-source.json"
    command("generate-canonical-guard", [sys.executable, "-I", PACKAGE / "build_guard.py",
            "--canonical", canonical_parent, "--bridge", PACKAGE / "RegionBridgeB3e8.lean",
            "--output", generated_guard, "--manifest", generated_manifest], 120, cwd=ROOT)
    need(generated_guard.read_bytes() == (PACKAGE / generated_guard.name).read_bytes(),
         "independent canonical inline type guard bytes")
    need(generated_manifest.read_bytes() == (PACKAGE / "guard-source.json").read_bytes(),
         "independent canonical inline derivation binding")
    derived = json.loads(generated_manifest.read_text())
    need(derived["required_axiom_reports"] ==
         MANIFEST["required_axiom_reports"]["RegionBridgeTypeGuardB3e8"],
         "all five original bridge declarations and six independent guards")
    need(derived["both_bridge_inline_bodies_match"] is True and
         derived["expanded_rejection_premise"] is True,
         "complete original H3 bodies and expanded rejection premise")
    MODULES.mkdir()
    for module in COMPILE_ORDER:
        shutil.copyfile(PACKAGE / (module + ".lean"), MODULES / (module + ".lean"))
    for name in ["check.py", "gate-manifest.json", "build_guard.py", "guard-source.json"]:
        shutil.copyfile(PACKAGE / name, RESULT / name)
    shutil.copyfile(HARNESS / MANIFEST["workflow_path"], RESULT / "workflow.yml")
    shutil.copyfile(canonical_parent, RESULT / "canonical-parent.lean")
    write_json("source-binding.json", {
        "session_id": SESSION, "harness_commit": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_workflow_ref": os.environ.get("GITHUB_WORKFLOW_REF"),
        "driver_sha256": sha(PACKAGE / "check.py"),
        "gate_manifest_sha256": sha(PACKAGE / "gate-manifest.json"),
        "workflow_sha256": sha(HARNESS / MANIFEST["workflow_path"]),
        "package_files": files, "verified_prefix": prefix_record,
        "canonical_parent": parent_record, "canonical_inputs": canonical,
        "catalog_meta": catalog["meta"], "guard_source_sha256": sha(generated_manifest),
        "verified_prefix_commit": MANIFEST["verified_prefix_commit"],
        "verified_prefix_actual_gate": MANIFEST["verified_prefix_actual_gate"],
        "upstream_commit": MANIFEST["upstream_commit"], "formal_commit": MANIFEST["formal_commit"],
        "exact_previously_verified_prefix_bytes": True,
        "original_mode_row_obligations_in_exact_prefix": 922,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    save_memory_policy()
    write_json("status.json", {"status": "REGIONAL_SOURCE_BOUND_LEAN_PENDING",
               "session_id": SESSION, "regional_bridge_compiled": False,
               "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})'''


ACCEPTANCE = r'''    write_json("status.json", {
        "status": "REGIONAL_BRIDGE_CONDITIONAL_VERIFIED", "session_id": SESSION,
        "source_binding_sha256": sha(RESULT / "source-binding.json"),
        "guard_source_sha256": sha(RESULT / "guard-source.json"),
        "dependency_pins_sha256": sha(RESULT / "dependency-pins.json"),
        "native_imports_sha256": sha(RESULT / "native-imports.json"),
        "memory_policy_sha256": sha(RESULT / "memory-policy.json"),
        "commands_sha256_at_acceptance": sha(RESULT / "commands.json"),
        "canonical_H3_type": MANIFEST["required_type"],
        "canonical_H3_definition_checked": True,
        "expanded_rejection_premise_checked": True, "pointwise_row_cover_checked": True,
        "both_original_inline_regional_H3_contracts_checked": True,
        "original_mode_row_obligations_in_exact_prefix": 922,
        "all_regional_row_premises_remain_explicit": True,
        "bridge_declarations_audited": 5, "independent_guard_theorems": 6,
        "strict_warning_check": True, "synchronous_elaboration": True, "single_thread": True,
        "conditional_prefix_compiled": True, "conditional_prefix_kernel_replayed": True,
        "regional_bridge_compiled": True, "regional_bridge_kernel_replayed": True,
        "type_guard_compiled": True, "type_guard_kernel_replayed": True,
        "axiom_audits": audits,
        "objects": [record(p) for p in sorted(MODULES.glob("*.olean*"))],
        "compiled_prefix_bytes": (MODULES / "H3ConditionalSuffixB3e8.lean").stat().st_size,
        "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None})
    print((RESULT / "status.json").read_text(), flush=True)'''


def main():
    need(info(BASE / "check.py")["git_blob"] == "534a46e45bcab40a9ec9b314ae993fbe7c36b696",
         "actual accepted driver identity")
    source = OLD.replace('"""Exact single-file conditional H3 prefix gate. No complete H3 verdict."""',
                         '"""Exact regional H3 bridge gate. No row closures or complete H3 verdict."""')
    source = source.replace('ORIGINAL = ROOT / "original"\nNUMERIC = ROOT / "numeric"',
                            'VERIFIED_PREFIX = ROOT / "verified-prefix"')
    source = source.replace('COMPILE_ORDER = ["H3ConditionalSuffixB3e8", "ConditionalSuffixContractB3e8"]',
                            "COMPILE_ORDER = " + repr(COMPILE))
    a, b = source.index('TABLES = '), source.index('\ndef need(')
    source = source[:a] + source[b:]
    source = replace_function(source, "literal_contract", "")
    source = replace_function(source, "source", SOURCE)
    check = function(source, "check")
    check = check.replace('need(len(audits) == 32, "five original and 27 independent named axiom reports")',
                          'need(len(audits) == 16, "five prefix, five bridge and six independent named reports")')
    check = check.replace('"all four strict compile/replay commands"', '"all six strict compile/replay commands"')
    check = check[:check.index('    write_json("status.json", {')] + ACCEPTANCE
    source = replace_function(source, "check", check)
    collect = function(source, "collect")
    collect = collect.replace('".py", ".yml", ".toml"}', '".py", ".yml", ".toml", ".lean"}')
    a = collect.index('    contract = RESULT / "ConditionalSuffixContractB3e8.lean"')
    b = collect.index('    payload, index = {}, {}', a)
    collect = collect[:a] + '''    selected += sorted(p for p in MODULES.glob("*.lean")
                       if p.is_file() and not p.is_symlink())
    selected += sorted(p for p in (RESULT / "canonical-sources").glob("*.lean")
                       if p.is_file() and not p.is_symlink())
''' + collect[b:]
    collect = collect.replace("e1052-conditional-suffix-", "e1052-region-bridge-")
    collect = collect.replace("H3_CONDITIONAL_SUFFIX_", "H3_REGION_BRIDGE_")
    source = replace_function(source, "collect", collect)
    ast.parse(source)
    (HERE / "check.py").write_text(source)
    shutil.copyfile(BASE / "modules/H3ConditionalSuffixB3e8.lean", HERE / "H3ConditionalSuffixB3e8.lean")
    shutil.copyfile(ROOT / "h3-work/region-bridge-b3e8/lemmas/E1052SessionB3e8/RegionBridge.lean",
                    HERE / "RegionBridgeB3e8.lean")
    workflow = (BASE / "workflow.yml").read_text()
    workflow = workflow.replace("Verify conditional E1052 suffix prefix b3e8", "Verify regional E1052 bridge b3e8")
    workflow = workflow.replace("e1052-conditional-suffix-b3e8", "e1052-region-bridge-b3e8")
    workflow = workflow.replace("session-b3e8/conditional-suffix", "session-b3e8/region-bridge")
    workflow = workflow.replace("conditional-suffix-b3e8-input", "region-bridge-b3e8-input")
    workflow = workflow.replace("conditional-suffix-b3e8-result", "region-bridge-b3e8-result")
    workflow = workflow.replace("  conditional-prefix:", "  regional-bridge:")
    a = workflow.index("    paths:\n")
    b = workflow.index("\npermissions:", a)
    paths = [WORKFLOW] + [PACKAGE + "/" + name for name in [
        "check.py", "gate-manifest.json", "build_guard.py", "guard-source.json",
        *[m + ".lean" for m in COMPILE]]]
    workflow = workflow[:a] + "    paths:\n" + "".join("      - '" + p + "'\n" for p in paths) + workflow[b:]
    a = workflow.index("      - name: Read the immutable original conditional prefix")
    b = workflow.index("      - name: Read pinned canonical reductions", a)
    verified = '''      - name: Read the exact already verified conditional prefix
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          ref: ab2c89cdaefefead0c0eb674a718757d1d0bbbfa
          path: verified-prefix
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
            /verification/erdos1052/session-b3e8/conditional-suffix/H3ConditionalSuffixB3e8.lean

'''
    workflow = workflow[:a] + verified + workflow[b:]
    workflow = workflow.replace("Read this event's exact owned prefix package", "Read this event's exact owned regional package")
    workflow = workflow.replace("Regenerate the source, reverse it, and bind exact original literal targets",
                                "Bind immutable sources and derive independent canonical inline contracts")
    workflow = workflow.replace("Strictly compile and replay the prefix and exact literal contract",
                                "Strictly compile and replay the prefix, bridge, and independent type guard")
    (HERE / "workflow.yml").write_text(workflow)
    manifest = copy.deepcopy(OLD_MANIFEST)
    for key in ["prefix_commit", "prefix_path", "numeric_commit", "numeric_path", "generation_inputs",
                "source_reversal_required", "original_literal_values", "original_literal_table_equalities"]:
        del manifest[key]
    manifest.update({
        "schema": "e1052-region-bridge-gate-v1", "package_path": PACKAGE, "workflow_path": WORKFLOW,
        "workflow_sha256": info(HERE / "workflow.yml")["sha256"],
        "verified_prefix_commit": "ab2c89cdaefefead0c0eb674a718757d1d0bbbfa",
        "verified_prefix_path": "verification/erdos1052/session-b3e8/conditional-suffix/H3ConditionalSuffixB3e8.lean",
        "verified_prefix_actual_gate": {
            "run_id": 49244597884, "artifact_id": 16730623835,
            "artifact_sha256": "59a9b97ad65d19d444936e11e7c39513cf19dcea043f7b62364984da4d9fbf21",
            "driver_git_blob": "534a46e45bcab40a9ec9b314ae993fbe7c36b696",
            "status": "CONDITIONAL_PREFIX_VERIFIED", "original_literal_table_equalities": 24,
            "original_literal_values": 922, "full_H3_proof": False},
        "canonical_parent_path": OLD_MANIFEST["upstream_inputs"][-1]["path"],
        "canonical_parent_binding": GUARD["canonical_source"],
        "bridge_original_owned_path": "lemmas/E1052SessionB3e8/RegionBridge.lean",
        "bridge_source_review": {
            "original_static_report_git_blob": "3ad77fe1eb3a01fc51c4a8c99c6939368fbb9680",
            "independent_report_git_blob": "7616cb8eca7ad494ba66b5b77fd9a3bc4ef08ca5",
            "independent_reviewer_git_blob": "bb0916070783fd28c51095a732c3852642c5a3bc",
            "source_only_no_prior_Lean_acceptance": True},
        "compile_order": COMPILE,
        "required_axiom_reports": {
            "H3ConditionalSuffixB3e8": OLD_MANIFEST["required_axiom_reports"]["H3ConditionalSuffixB3e8"],
            "RegionBridgeB3e8": [], "RegionBridgeTypeGuardB3e8": GUARD["required_axiom_reports"]},
        "proof_scope": "Conditional regional bridge from explicit rejected-search or local-row premises to the exact original inline mathematical H3 assertion with region w inserted. All five bridge declarations and six independent type guards audited; no concrete row closures or whole H3 proof.",
        "original_mode_row_obligations_in_exact_prefix": 922,
        "allowed_standard_axioms": ["Classical.choice", "Quot.sound", "propext"],
        "required_named_axiom_reports": 16,
    })
    manifest["package_files"] = {name: info(HERE / name) for name in [
        "check.py", "build_guard.py", "guard-source.json", *[m + ".lean" for m in COMPILE]]}
    (HERE / "gate-manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    unchanged = ["need", "sha", "git_blob", "record", "write_json", "git", "host_memory", "command",
                 "install", "cache", "prepare", "build", "lean_environment", "check_messages", "bound",
                 "save_memory_policy", "module_objects"]
    for name in unchanged:
        need(function(OLD, name) == function(source, name), "control changed: " + name)
    (HERE / "driver.diff").write_text("".join(difflib.unified_diff(
        OLD.splitlines(True), source.splitlines(True), fromfile="accepted-base-check.py", tofile="regional-check.py")))
    (HERE / "workflow.diff").write_text("".join(difflib.unified_diff(
        (BASE / "workflow.yml").read_text().splitlines(True), workflow.splitlines(True),
        fromfile="accepted-base-workflow.yml", tofile="regional-workflow.yml")))
    report = {"schema": "e1052-region-bridge-gate-derivation-v1", "source_only": True,
              "session_id": "sess-20261214-0606-b3e8", "accepted_driver": info(BASE / "check.py"),
              "new_driver": info(HERE / "check.py"), "unchanged_functions": unchanged,
              "changed_functions": ["source", "check", "collect"], "removed_function": "literal_contract",
              "same_strict_compile_flags": True, "same_no_M_policy": True,
              "same_1200_second_compile_replay_bounds": True, "separate_kernel_replay_each_module": True,
              "prefix_byte_identical": info(HERE / "H3ConditionalSuffixB3e8.lean") ==
                  info(BASE / "modules/H3ConditionalSuffixB3e8.lean"),
              "frozen_bridge_byte_identical": info(HERE / "RegionBridgeB3e8.lean") == GUARD["bridge_source"],
              "compile_order": COMPILE, "named_axiom_reports": 16,
              "new_Lean_execution": False, "workflow_launched": False, "Git_refs_changed": False,
              "concrete_row_closures_supplied": 0, "full_H3_proof": False, "stock_verdict": None}
    (HERE / "derivation-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "SOURCE_GATE_PREPARED_LEAN_PENDING", "unchanged_functions": len(unchanged),
                      "driver": info(HERE / "check.py"), "guard": info(HERE / "RegionBridgeTypeGuardB3e8.lean")}, indent=2))


if __name__ == "__main__":
    need(__debug__, "optimized Python is not permitted")
    main()
