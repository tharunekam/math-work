#!/usr/bin/env python3
"""Reproduce the claimed Group512 gate with unchanged four-leaf acceptance logic."""
import argparse
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[4]
PREFIX = "verification/e107-reduced-9538/session-8738/group512"
SOURCES = "lemmas/E107Session8738/PacketGroups/Group512"
SESSION = "sess-20261214-0409-8738"
CLAIM = "9a3b705db20075c899e7fd09c14b8b2ff919282d"
CLAIM_SHA256 = "36385327473a58d25f0453b27f419a4256c4523bddf52aa8d1eb02e3ed26f62e"
MANIFEST_SHA256 = "98f701161ef8dbe2634edef52c18f9c74afdf9b2efc7207a931ed11fac65348f"
SOURCE_REVIEW_SHA256 = "cc074b7d9216eda29bba9560adc4109afeb498c3deb7e1d5e3d6c2a5fc71a097"
LINT_REVIEW_SHA256 = "fa13fd0c86b48adaaa9fd4846ae65e7922405b52b22aa3b2080a3b83981f9ad6"
CURRENT_COMPARISON_SHA256 = "1e7fdbf526c679cb3503b1d1722048e20a2600a4dabf56e115f1cdbf3b12f009"
BASE_ACTIVATION = "beaf2d28b5cf673e6ff11abd3f3de3d85aef665d"
BASE_PREFIX = "verification/e107-reduced-9538/session-8738/group256/gate/rebound"
UPSTREAM = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
TOOLS = "56c04ca50ec38467fe6009ec6e9a04e1d56a90ae"
LIVE = ".github/workflows/e107-packet-group512-8738.yml"
PINS = {
    "check.py": "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66",
    "request.json": "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58",
    "e107-packet-group256-8738.yml": "825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42",
    "staging-manifest.json": "b8c99373a82dcc61fa82f41392cb640c5b7aaedd4ada1e370a004b103e5020c0",
    "helper-source.py": "2485075013ccd3776f0a0e3fa509a61cbf0552298d3e15935f9e0d8f68bf008c",
    "peer-root-review.json": "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c",
    "independent-gate-review.json": "ebf48e755eeeaa4d87a752eeec30f8d032b9e11f7d169fc51480c22e8031d19b",
    "current-input-comparison.json": "4b94e70f48c549fdedccb65aa1199e72c2d0632c8a270077b6bd1ca4760e7872",
}
INVENTORIES = {"stock_checks": 7, "native_sources": 12, "generated_audits": 5,
               "strict_compiler_fresh_kernel_pairs": 17, "public_type_examples": 21,
               "ordered_native_axiom_reports": 37, "positioned_native_audit_messages": 74,
               "raw_commands_if_complete": 41}
SCOPE = (
    "Exact Group512 sibling completion: unchanged peer-owned private-representation Root refactor, "
    "original three-premise [512,768) quadrant reduction and original four-premise [512,657) "
    "intermediate reduction; isolated original leaves19/20/21/22 for [512,604), [604,612), "
    "[612,622), [622,657); namespace-only validation copies and unconditional composition of "
    "the exact third-quadrant.H1. Only cases512 through656 close. The other quadrant premises "
    "[657,716) and [716,768), all other root premises, the complete990 packet, registered H2 "
    "and publication remain outside this scope."
)


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {k: row[k] for k in ("bytes", "sha256", "git_blob")}


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def put(name, raw):
    path = GATE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()


def tree(root, ref, paths):
    result = {}
    for line in git(root, "ls-tree", "-r", "--full-tree", ref, "--", *paths).splitlines():
        metadata, path = line.split("\t", 1)
        mode, kind, blob = metadata.split()
        assert kind == "blob" and mode in {"100644", "100755"}
        result[path] = blob
    return result


def helpers(raw):
    names = {"helpers", "substitute", "source_contracts", "closure_tests"}
    definitions = [n for n in ast.parse(raw.decode()).body if isinstance(n, ast.FunctionDef) and n.name in names]
    assert {n.name for n in definitions} == names
    namespace = {"ast": ast, "copy": copy, "hashlib": hashlib, "re": re, "REPO": REPO, "fp": fp, "pin": pin}
    exec(compile(ast.Module(body=definitions, type_ignores=[]), "pinned-group256-static-helpers", "exec"), namespace)
    return namespace


def make_driver(raw, h):
    changes = [("scope display name", "Group256", "Group512"),
               ("scope schema and receipt keys", "group256", "group512")]
    for before, after in (("06", "19"), ("07", "20"), ("08", "21"), ("09", "22")):
        for prefix in ("leaf", "wrapper", "Leaf"):
            changes.append((prefix + before + " identity", prefix + before, prefix + after))
    changes.extend([
        ("three-premise third quadrant", "[4, 4, 4, 0, 0, 0, 0]", "[4, 3, 4, 0, 0, 0, 0]"),
        ("exact closed interval", "cases256 through365", "cases512 through656"),
    ])
    driver, trace = h["substitute"](raw, changes)
    before, after = h["helpers"](raw.decode()), h["helpers"](driver.decode())
    assert len(before) == 17 and before == after
    compile(driver, "Group512.check.py", "exec")
    return driver, trace, before


def source_request(old, manifest, claim, source_checkpoint):
    assert manifest["session_id"] == SESSION and manifest["claim_commit"] == CLAIM
    assert manifest["claim_sha256"] == CLAIM_SHA256 and manifest["exact_interval"] == [512, 657]
    assert manifest["conditional_quadrant_interval"] == [512, 768]
    assert manifest["other_quadrant_premises_not_discharged"] == [[657, 716], [716, 768]]
    assert len(manifest["written_sources"]) == 11 and len(manifest["read_only_prerequisites"]) == 1
    rows = {r["id"]: r for r in manifest["written_sources"]}
    required = ["quadrant", "intermediate", "leaf19", "leaf20", "leaf21", "leaf22",
                "wrapper19", "wrapper20", "wrapper21", "wrapper22", "closure"]
    assert set(rows) == set(required)
    all_pins = manifest["read_only_prerequisites"] + manifest["written_sources"]
    assert tree(REPO, source_checkpoint, [r["path"] for r in all_pins]) == {r["path"]: r["git_blob"] for r in all_pins}
    originals = {r["id"]: r for r in claim["frozen_inputs"]}
    for row in all_pins:
        assert fp((REPO / row["path"]).read_bytes()) == pin(row)
    for row in manifest["written_sources"]:
        raw = (REPO / row["path"]).read_bytes()
        assert re.findall(rb"^import ([A-Za-z0-9_.]+)\s*$", raw, re.M) == [m.encode() for m in row["imports"]]
        if row["role"] == "stock-compatible-original":
            original = originals[row["id"]]
            assert pin(row["original"]) == pin(original)
            at = row["insertion_offset"]
            assert raw[at:at + 1] == b"!" and fp(raw[:at] + raw[at + 1:]) == pin(original)
            assert row["original_source_path"] == original["path"]
            assert tree(REPO, original["source_commit"], [original["path"]]) == {original["path"]: original["git_blob"]}
        elif row["role"] == "validation-only-namespaced-original":
            original = (REPO / row["original_owned_path"]).read_bytes()
            at = row["namespace_insertion_offset"]
            assert raw == original[:at] + row["inserted_prefix"].encode() + original[at:] + row["appended_suffix"].encode()
            assert len(raw) - len(original) == 64
    root = copy.deepcopy(old["stages"][0])
    prereq = manifest["read_only_prerequisites"][0]
    assert root["source_path"] == prereq["path"] and pin(root) == pin(prereq)
    assert tree(REPO, prereq["source_commit"], [prereq["path"]]) == {prereq["path"]: prereq["git_blob"]}
    root_id = root["expected"]["problem"]
    root_ns = root["expected"]["theorem"].removesuffix(".main")
    quadrant_ns = root_ns + "_H3_R2"
    intermediate_ns = quadrant_ns + "_H1_R1"
    assert rows["quadrant"]["target"] == root_ns + ".H3"
    assert rows["intermediate"]["target"] == quadrant_ns + ".H1"
    stages = [root]
    for stage_id in ["quadrant", "intermediate", "leaf19", "leaf20", "leaf21", "leaf22"]:
        row = rows[stage_id]
        kind = "reduction" if stage_id in {"quadrant", "intermediate"} else "step"
        problem = Path(row["upstream_path"]).name.removesuffix(".lean")
        assert len(row["imports"]) == 1
        expected = {"type": kind, "problem": problem, "theorem": row["theorem"],
                    "imports": row["imports"][0], "target": row["target"], "verdict": "accepted",
                    "reason": root["expected"]["reason"]}
        if kind == "reduction":
            expected["module"] = row["module"]
        stages.append({"id": stage_id, "path": row["upstream_path"], "source_path": row["path"], **pin(row),
                       "module": row["module"], "imports": row["imports"],
                       "hypothesis_count": row["hypothesis_count"], "expected": expected})
    assert stages[1]["expected"]["problem"] == root_id + ".H3.R2"
    assert stages[2]["expected"]["problem"] == root_id + ".H3.R2.H1.R1"
    assert stages[1]["module"] == quadrant_ns.replace("OMA.", "OMAReductions.", 1)
    assert stages[2]["module"] == intermediate_ns.replace("OMA.", "OMAReductions.", 1)
    validation = []
    for ordinal, number in enumerate(range(19, 23), 1):
        leaf, row = rows[f"leaf{number}"], rows[f"wrapper{number}"]
        assert leaf["target"] == row["target"] == intermediate_ns + ".H" + str(ordinal)
        assert leaf["imports"] == row["imports"] == [stages[2]["module"]]
        validation.append({"id": row["id"], "source_path": row["path"], **pin(row),
                           **{k: row[k] for k in ("module", "imports", "namespace", "theorem", "target", "hypothesis_count")},
                           "original_stock_stage": leaf["id"]})
    close = rows["closure"]
    assert close["target"] == stages[2]["expected"]["target"]
    assert close["imports"] == [r["module"] for r in validation]
    expected_term = "theorem closed : " + close["target"] + " :=\n  " + intermediate_ns + ".main\n    " + "\n    ".join(r["theorem"] for r in validation)
    assert (REPO / close["path"]).read_text().count(expected_term) == 1
    validation.append({"id": "close_group", "source_path": close["path"], **pin(close),
                       **{k: close[k] for k in ("module", "imports", "theorem", "target", "hypothesis_count")}})
    examples = []
    for stage in stages[:3]:
        ns = stage["expected"]["theorem"].removesuffix(".main")
        typ = " → ".join([ns + ".H" + str(i) for i in range(1, stage["hypothesis_count"] + 1)] + [stage["expected"]["target"]])
        if stage["id"] in rows:
            assert typ == rows[stage["id"]]["literal_type"]
        examples.append({"type": typ, "term": stage["expected"]["theorem"]})
    root_axioms = [root_ns + "." + name for name in ("main", "refuted_iff_raw", "trace_start", "trace_extend", "trace_finalize")]
    audits = [{"id": stage["id"], "module": "E107Group512OriginalAudit" + stage["id"][4:] + "_8738",
               "imports": [stage["module"]], "examples": copy.deepcopy(examples) + [
                   {"type": stage["expected"]["target"], "term": "OMA.solution"}],
               "axiom_names": root_axioms + [quadrant_ns + ".main", intermediate_ns + ".main", "OMA.solution"]}
              for stage in stages[3:]]
    audits.append({"id": "combined", "module": "E107Group512CombinedAudit8738", "imports": [close["module"]],
                   "examples": [{"type": r["target"], "term": r["theorem"]} for r in validation],
                   "axiom_names": [r["theorem"] for r in validation]})
    return stages, validation, audits


def workflow(raw, stages, validation):
    text = raw.decode().replace("Group256", "Group512").replace("group256", "group512")
    text = text.replace(PREFIX + "/gate/rebound", PREFIX + "/gate")
    start = text.index("    paths:\n"); end = text.index("permissions:\n", start)
    paths = [PREFIX + "/gate/check.py", PREFIX + "/gate/request.json", LIVE] + [r["source_path"] for r in stages + validation]
    text = text[:start] + "    paths:\n" + "".join("      - '" + p + "'\n" for p in paths) + text[end:]
    start = text.index("          sparse-checkout: |\n"); end = text.index("      - name: Preserve the actual workflow", start)
    paths = [PREFIX + "/gate/", stages[0]["source_path"], SOURCES + "/", LIVE]
    text = text[:start] + "          sparse-checkout: |\n" + "".join("            /" + p + "\n" for p in paths) + text[end:]
    assert "Group256" not in text and "group256" not in text and "Case373" not in text
    assert "permissions:\n  contents: read\n" in text and "timeout-minutes: 335" in text
    assert "if: always()" in text and "sudo fallocate -l 16G" in text
    assert set(re.findall(r"uses: (\S+)", raw.decode())) == set(re.findall(r"uses: (\S+)", text))
    def normalized(value):
        value = re.sub(r"    paths:\n[\s\S]*?(?=permissions:\n)", "    paths: <EXACT_SOURCE_PATHS>\n", value)
        a = value.index("          sparse-checkout: |\n"); b = value.index("      - name: Preserve the actual workflow", a)
        return value[:a] + "          sparse-checkout: <EXACT_DRIVER_PATHS>\n" + value[b:]
    inverse = text.replace("Group512", "Group256").replace("group512", "group256")
    inverse = inverse.replace("      DRIVER: " + PREFIX.replace("group512", "group256") + "/gate\n",
                              "      DRIVER: " + BASE_PREFIX + "\n")
    assert normalized(inverse) == normalized(raw.decode())
    return text.encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--source-checkpoint", required=True)
    cli.add_argument("--require-lint", action="store_true")
    cli.add_argument("--enable-reviewed-request", action="store_true")
    args = cli.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", args.source_checkpoint)
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    assert all(fp(raw)["sha256"] == PINS[name] for name, raw in baseline.items())
    for name in ("check.py", "request.json", "e107-packet-group256-8738.yml", "staging-manifest.json"):
        source_path = BASE_PREFIX + "/" + name
        assert tree(REPO, BASE_ACTIVATION, [source_path]) == {source_path: fp(baseline[name])["git_blob"]}
    h = helpers(baseline["helper-source.py"])
    old = json.loads(baseline["request.json"])
    assert old["enabled"] is True and old["upstream"]["commit"] == UPSTREAM
    assert git(args.upstream, "rev-parse", "HEAD") == UPSTREAM
    assert git(args.upstream, "rev-parse", "HEAD:tools") == TOOLS
    trusted = old["upstream"]["trusted_files"]
    assert len(trusted) == 103 and len(old["canonical"]) == 6
    assert tree(args.upstream, "HEAD", ["tools"]) == {r["path"]: r["git_blob"] for r in trusted if r["path"].startswith("tools/")}
    assert tree(args.upstream, "HEAD", [r["path"] for r in trusted + old["canonical"]]) == {r["path"]: r["git_blob"] for r in trusted + old["canonical"]}
    for row in trusted:
        assert fp((args.upstream / row["path"]).read_bytes()) == pin(row)
    claim_raw = (REPO / PREFIX / "claim.json").read_bytes()
    manifest_raw = (REPO / PREFIX / "source-manifest.json").read_bytes()
    assert fp(claim_raw)["sha256"] == CLAIM_SHA256 and fp(manifest_raw)["sha256"] == MANIFEST_SHA256
    assert tree(REPO, CLAIM, [PREFIX + "/claim.json"]) == {PREFIX + "/claim.json": fp(claim_raw)["git_blob"]}
    assert tree(REPO, args.source_checkpoint, [PREFIX + "/source-manifest.json"]) == {PREFIX + "/source-manifest.json": fp(manifest_raw)["git_blob"]}
    claim, manifest = json.loads(claim_raw), json.loads(manifest_raw)
    stages, validation, audits = source_request(old, manifest, claim, args.source_checkpoint)
    review_raw = (REPO / PREFIX / "source-review/review.json").read_bytes()
    assert fp(review_raw)["sha256"] == SOURCE_REVIEW_SHA256
    reviewed = json.loads(review_raw)
    assert reviewed["status"] == "SOURCE_REVIEW_PASS_LEAN_NOT_EXECUTED"
    assert reviewed["source_manifest"] == fp(manifest_raw) and reviewed["claim_commit"] == CLAIM
    assert reviewed["exact_interval"] == [512, 657] and reviewed["case_count"] == 145
    assert reviewed["stock_hypothesis_counts"] == [4, 3, 4, 0, 0, 0, 0]
    assert reviewed["all_four_original_premises_supplied_in_order"] is True
    assert reviewed["reconstruction_data_and_raw_predicate_byte_identical_across_owned_reducers"] is True
    put("independent-source-review.json", review_raw)
    comparison_raw = (REPO.parent / "audit/group512-upstream-current-8738.json").read_bytes()
    assert fp(comparison_raw)["sha256"] == CURRENT_COMPARISON_SHA256
    comparison = json.loads(comparison_raw)
    assert comparison["old_commit"] == UPSTREAM and comparison["new_commit"] == "f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd"
    assert comparison["trusted_files_compared"] == 109 and comparison["changed_files"] == []
    assert comparison["all_bound_inputs_identical"] is True
    assert comparison["tools_tree_before"] == comparison["tools_tree_after"] == TOOLS
    put("current-input-comparison.json", comparison_raw)
    assert not tree(args.upstream, "HEAD", [r["path"] for r in stages]), "A candidate already exists on the pinned upstream"
    peer = json.loads(baseline["peer-root-review.json"])
    assert peer["status"] == "PEER_ROOT_STATIC_SOURCE_AND_CURRENT_LINT_REVIEW_PASS"
    assert peer["source"]["path"] == stages[0]["source_path"] and pin(peer["source"]) == pin(stages[0])
    assert peer["literal_main_type"] == audits[0]["examples"][0]["type"]
    request = copy.deepcopy(old)
    request.update(schema="e107-group512-stock-native-v1", session=SESSION, claim_commit=CLAIM,
                   enabled=args.enable_reviewed_request, scope=SCOPE, stages=stages,
                   validation_sources=validation, audits=audits, workflow_path=LIVE,
                   native_seed_stock_stage="leaf22")
    request["root_prerequisite"] = {
        "status": "UNCHANGED_IMMUTABLE_PEER_ROOT_FIRST_STOCK_STAGE_REQUIRED",
        "peer_owner": peer["peer_owner"], "source_checkpoint": peer["peer_source_checkpoint"],
        "source": peer["source"], "public_contract_unchanged": True,
        "independent_review": {"path": PREFIX + "/gate/baseline/peer-root-review.json", **fp(baseline["peer-root-review.json"])},
        "first_required_execution": "The unmodified stock root check precedes quadrant and Group512 checks; failure aborts descendants.",
        "prior_Lean_or_kernel_acceptance_inferred": False, "four_root_premises_discharged": False,
    }
    request["provenance"]["group512"] = {
        "session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
        "source_manifest": {"path": PREFIX + "/source-manifest.json", **fp(manifest_raw)},
        "independent_source_review": {"path": PREFIX + "/gate/independent-source-review.json", **fp(review_raw)},
        "claim": {"path": PREFIX + "/claim.json", **fp(claim_raw)},
        "baseline_activation": BASE_ACTIVATION, "baseline_group256": PINS,
        "baseline_root_binding_preserved_historically": old["root_prerequisite"],
        "original_source_commit": manifest["original_source_commit"],
        "original_bank_checkpoint": manifest["original_bank_checkpoint"],
        "read_only_prerequisites": manifest["read_only_prerequisites"],
        "original_leaf_intervals": [[512, 604], [604, 612], [612, 622], [622, 657]],
        "conditional_quadrant_interval": [512, 768], "conditional_quadrant_hypothesis_count": 3,
        "closed_interval": [512, 657], "only_closed_target": stages[2]["expected"]["target"],
        "other_quadrant_premises_not_discharged": [[657, 716], [716, 768]],
        "source_changes": "One documented ! header byte per original reducer/leaf; wrappers insert exactly64 namespace bytes; closure applies the original four-premise reducer to four exact wrapper solutions.",
        "all_original_credits_preserved": True, "inventories": INVENTORIES,
        "full_quadrant_proved": False, "all_990_proved": False, "registered_H2_proved": False,
        "publication_scope_claimed": False, "fresh_then_current_upstream_check_required_before_submission": True,
        "current_upstream_input_comparison": {"path": PREFIX + "/gate/current-input-comparison.json", **fp(comparison_raw),
            "observed_commit": comparison["new_commit"], "all_109_inputs_and_complete_tools_tree_identical": True},
    }
    for key in ("runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"):
        assert request[key] == old[key]
    for key, value in old["provenance"].items():
        assert request["provenance"][key] == value
    assert [r["hypothesis_count"] for r in stages] == [4, 3, 4, 0, 0, 0, 0]
    assert len(stages + validation) == 12 and len(audits) == 5
    assert sum(len(r["examples"]) for r in audits) == 21 and sum(len(r["axiom_names"]) for r in audits) == 37
    assert len(stages) + 2 * (len(stages + validation) + len(audits)) == 41
    driver, changes, unchanged = make_driver(baseline["check.py"], h)
    request_raw = enc(request)
    draft = workflow(baseline["e107-packet-group256-8738.yml"], stages, validation)
    assert not (REPO / LIVE).exists(), "Do not regenerate a live workflow"
    contracts = h["source_contracts"](stages, validation)
    tests = h["closure_tests"](driver, request)
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_raw)["sha256"])
    lint_pin = None
    if args.require_lint:
        lint_dir = REPO / PREFIX / "source-review/current-lint"
        lint_raw = (lint_dir / "review.json").read_bytes()
        assert fp(lint_raw)["sha256"] == LINT_REVIEW_SHA256
        lint = json.loads(lint_raw)
        assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and lint["upstream_pin"] == UPSTREAM
        assert lint["source_manifest_sha256"] == MANIFEST_SHA256
        all_inputs = {r["path"]: r for r in trusted + old["canonical"]}
        for row in lint["inputs"]:
            assert row == {"path": row["path"], **pin(all_inputs[row["path"]])}
        assert [r["id"] for r in lint["stages"]] == [r["id"] for r in stages]
        for actual, stage in zip(lint["stages"], stages):
            assert actual["source"] == pin(stage) and actual["source_path"] == stage["source_path"]
            assert actual["path"] == stage["path"] and actual["hypothesis_count"] == stage["hypothesis_count"]
            assert actual["exit_code"] == 0 and actual["verdict"]["ok"] is True
            assert actual["verdict"]["errors"] == [] and actual["stderr"]["bytes"] == 0
            for key in ("type", "problem", "theorem", "imports", "target"):
                assert actual["verdict"][key] == stage["expected"][key]
            for suffix in ("stdout", "stderr"):
                stream = (lint_dir / (stage["id"] + "." + suffix)).read_bytes()
                assert fp(stream) == actual[suffix]
                put("current-lint/" + stage["id"] + "." + suffix, stream)
        assert lint["all_input_and_candidate_hashes_unchanged"] is True
        assert lint["lean_executed"] is False and lint["kernel_acceptance_claimed"] is False
        lint_script = (REPO / PREFIX / "source-review/current_lint_preflight.py").read_bytes()
        assert fp(lint_script) == lint["script"]
        put("current-lint/review.json", lint_raw)
        put("current-lint/reviewed-preflight.py", lint_script)
        lint_pin = {"path": PREFIX + "/gate/current-lint/review.json", **fp(lint_raw)}
    if args.enable_reviewed_request:
        assert args.require_lint, "Enablement preparation requires the complete static lint receipt"
    put("check.py", driver); put("request.json", request_raw); put("e107-packet-group512-8738.yml", draft)
    put("source-contract-review.json", enc(contracts)); put("import-closure-tests.json", enc(tests))
    report = {"status": "INACTIVE_GROUP512_GATE_STATIC_PREPARATION", "session": SESSION,
              "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
              "source_manifest": {"path": PREFIX + "/source-manifest.json", **fp(manifest_raw)},
              "baseline_activation": BASE_ACTIVATION, "baseline_pins": PINS,
              "driver": {**fp(driver), "reversible_exact_changes": changes, "inverse_restores_baseline_bytes": True,
                         "all_17_helper_bodies_byte_identical": True, "python_ast_parsed": True,
                         "helper_body_sha256": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in sorted(unchanged.items())}},
              "request": {**fp(request_raw), "enabled": request["enabled"],
                          "unchanged_blocks": ["runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"],
                          "historical_provenance_preserved": True, "stock_checker_modified": False},
              "workflow": {**fp(draft), "live_path": LIVE, "live_path_absent": True,
                           "all_actions_resources_permissions_timeouts_and_always_upload_unchanged": True},
              "inventories": INVENTORIES, "hypothesis_counts": [4, 3, 4, 0, 0, 0, 0],
              "source_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"]} for r in stages + validation],
              "audit_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"],
                            "types": len(r["examples"]), "axiom_reports": len(r["axiom_names"])} for r in audits],
              "static_lint_receipt": lint_pin, "only_closed_interval": [512, 657],
              "only_closed_target": stages[2]["expected"]["target"], "full_quadrant_proved": False,
              "all_990_proved": False, "registered_H2_proved": False, "new_Lean_execution": False,
              "new_CI_run": None, "publication_performed": False,
              "activation_prerequisites": ["Independent source and gate review", "Exact inactive native readback",
                  "Reviewed enabled request preparation", "Coordinator-approved single steward activation",
                  "Actual-run-bound independent artifact authentication"]}
    put("adaptation-review.json", enc(report))
    patch = []
    for name, after in (("check.py", driver), ("request.json", request_raw), ("e107-packet-group256-8738.yml", draft)):
        patch.extend(difflib.unified_diff(baseline[name].decode().splitlines(True), after.decode().splitlines(True),
                     fromfile="baseline/" + name, tofile=name.replace("group256", "group512")))
    put("adaptation.patch", "".join(patch).encode())
    paths = sorted(p for p in GATE.rglob("*") if p.is_file() and p != GATE / "staging-manifest.json")
    assert not any("lint-overlay-" in p.as_posix() or "__pycache__" in p.parts for p in paths)
    staging = {"session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
               "status": "INACTIVE_UNCOMPILED_GROUP512_GATE", "request_enabled": request["enabled"],
               "files": [{"path": p.relative_to(REPO).as_posix(), **fp(p.read_bytes())} for p in paths],
               "bound_stock_sources": stages, "bound_validation_sources": validation,
               "live_workflow_included": False, "activation_owner": "coordinator and shared-branch Git steward"}
    put("staging-manifest.json", enc(staging))
    print(json.dumps({"driver": fp(driver), "request": fp(request_raw), "workflow": fp(draft),
                      "review": fp(enc(report)), "manifest": fp(enc(staging)), "files": len(paths),
                      "unchanged_helpers": len(unchanged), "bounded_tests": len(tests["tests"]),
                      "source_contracts": contracts["source_count"], "inventories": INVENTORIES,
                      "static_lint_bound": lint_pin is not None, "new_Lean_or_CI_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
