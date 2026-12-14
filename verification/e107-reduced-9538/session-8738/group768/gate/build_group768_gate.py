#!/usr/bin/env python3
"""Prepare the exact three-leaf Group768 gate without Git or workflow mutations."""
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
PREFIX = "verification/e107-reduced-9538/session-8738/group768"
SOURCES = "lemmas/E107Session8738/PacketGroups/Group768"
SESSION = "sess-20261214-0409-8738"
CLAIM = "430b2d76cd953ad1cdadbd62f4248567b7d631cb"
CLAIM_SHA256 = "62adb60f13a2f71369edfa8774a8e83558201581971609e69fe4943461a8b97a"
MANIFEST_SHA256 = "323866ad5c3a439e382808d802fc2b491fa7f8950dc012598becc99b7d740ec1"
SOURCE_REVIEW_SHA256 = "70f9d756c40fe6b2bee648a6b69bd3e817f679a6598441c83dba9f8142ceafef"
PEER_REVIEW_SHA256 = "ff4801419c2308d00463b07268ea6b080403821a38b34740d524554360e2dd83"
PEER_READBACK_SHA256 = "d50cb54468125e17a42cef355059a78667f90ae308aaaed7bda9e43953302263"
PEER_COMMIT = "19e49a62a29d8db737a4f3144834053b67e4be17"
PEER_PATH = "lemmas/E107Session8f15/PacketGroups/Group883/Quadrant.lean"
BASE_COMMIT = "bab1919d990086cd091d1bc324facdd5980ed968"
BASE_PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/group366/gate"
UPSTREAM = "cbfc926c659efff8efbed5ce5b9bbbbc96d38f7a"
TOOLS = "56c04ca50ec38467fe6009ec6e9a04e1d56a90ae"
LIVE = ".github/workflows/e107-packet-group768-8738.yml"
PINS = {
    "check.py": "650f077b321b8895995b307680ec6b2c160eab4ab282f90c52e37f3df29e2dee",
    "request.json": "bbae77612ed2dd2d9b2f9612b36573f46a7271ce92ed29c38310d24706e5885b",
    "e107-packet-group366-82f0.yml": "b77499d90d47675d2809f86504b12ac40a258e717a3e657d1adcfb067a115c4b",
    "current-request.json": "99416af68c43390171f062a43139cf3a7a2b5243fb3c3d0efc6a50394f80a416",
    "helper-source.py": "2485075013ccd3776f0a0e3fa509a61cbf0552298d3e15935f9e0d8f68bf008c",
    "peer-root-review.json": "f4174a7af246056c6967f0f0002b90b4946bc3e7241475056efd74cb1e48741c",
}
INVENTORIES = {"stock_checks": 6, "native_sources": 10, "generated_audits": 4,
               "strict_compiler_fresh_kernel_pairs": 14, "public_type_examples": 16,
               "ordered_native_axiom_reports": 28, "positioned_native_audit_messages": 56,
               "raw_commands_if_complete": 34}
SCOPE = (
    "Exact Group768 sibling completion: unchanged peer-owned Root and two-premise [768,990) "
    "fourth-quadrant reducer; original three-premise [768,883) intermediate reduction; "
    "isolated original leaves30/31/32 for [768,793), [793,823), [823,883); namespace-only "
    "validation copies and unconditional composition of the exact fourth-quadrant.H1. "
    "Only cases768 through882 close. The other quadrant premise [883,990), other root "
    "premises, complete990 packet, registered H2 and publication remain outside this scope."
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


def static_helpers(raw):
    names = {"helpers", "substitute", "source_contracts", "closure_tests"}
    definitions = [n for n in ast.parse(raw.decode()).body if isinstance(n, ast.FunctionDef) and n.name in names]
    assert {n.name for n in definitions} == names
    changes = {"source_contracts": [("\"source_count\": 12", "\"source_count\": 10"),
                 ("four_original_leaf_audits_isolated", "three_original_leaf_audits_isolated")],
               "closure_tests": [("eighth-distinct-introduced-module", "seventh-distinct-introduced-module"),
                 ("assert len(cases) == 14", "assert len(cases) == 13")]}
    blocks, trace = [], []
    for node in definitions:
        text = ast.get_source_segment(raw.decode(), node)
        for before, after in changes.get(node.name, []):
            assert text.count(before) == 1 and after not in text
            text = text.replace(before, after)
            trace.append({"helper": node.name, "old": before, "new": after})
        blocks.extend(ast.parse(text).body)
    namespace = {"ast": ast, "copy": copy, "hashlib": hashlib, "re": re, "REPO": REPO, "fp": fp, "pin": pin}
    exec(compile(ast.Module(body=blocks, type_ignores=[]), "bounded-static-contract-helpers", "exec"), namespace)
    return namespace, trace


def make_driver(raw, h):
    changes = [("scope display name", "Group366", "Group768"),
               ("scope schema and receipt keys", "group366", "group768"),
               ("owning session", "sess-20261211-2255-82f0", SESSION),
               ("owned namespace suffix", "_82f0", "_8738"),
               ("closure module suffix", "CloseGroup82f0", "CloseGroup8738")]
    for before, after in (("10", "30"), ("11", "31"), ("12", "32")):
        for prefix in ("leaf", "wrapper", "Leaf"):
            changes.append((prefix + before + " identity", prefix + before, prefix + after))
    changes.extend([
        ("two-premise fourth quadrant", "[4, 4, 3, 0, 0, 0]", "[4, 2, 3, 0, 0, 0]"),
        ("unconditional first quadrant premise", "unconditional quadrant.H2 composition", "unconditional quadrant.H1 composition"),
        ("exact closed interval", "cases366 through375", "cases768 through882"),
    ])
    driver, trace = h["substitute"](raw, changes)
    before, after = h["helpers"](raw.decode()), h["helpers"](driver.decode())
    assert len(before) == 17 and before == after
    compile(driver, "Group768.check.py", "exec")
    return driver, trace, before


def source_request(current, manifest, claim, peer, readback, source_checkpoint):
    assert manifest["session_id"] == SESSION and manifest["claim_commit"] == CLAIM
    assert manifest["claim_sha256"] == CLAIM_SHA256 and manifest["exact_interval"] == [768, 883]
    assert manifest["conditional_quadrant_interval"] == [768, 990]
    assert manifest["other_quadrant_premises_not_discharged"] == [[883, 990]]
    assert len(manifest["written_sources"]) == 8 and len(manifest["read_only_prerequisites"]) == 2
    assert manifest["pending_read_only_prerequisites"] == [PEER_PATH]
    assert manifest["peer_quadrant_source_written_or_claimed"] is False
    pending = manifest["read_only_prerequisites"][1]
    assert pending["path"] == PEER_PATH and pending["source_commit"] is None and pending["sha256"] is None
    rows = {r["id"]: r for r in manifest["written_sources"]}
    assert set(rows) == {"intermediate", "leaf30", "leaf31", "leaf32", "wrapper30", "wrapper31", "wrapper32", "closure"}
    own_pins = manifest["read_only_prerequisites"][:1] + manifest["written_sources"]
    assert tree(REPO, source_checkpoint, [r["path"] for r in own_pins]) == {r["path"]: r["git_blob"] for r in own_pins}
    originals = {r["id"]: r for r in claim["frozen_inputs"]}
    for row in own_pins:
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
    root = copy.deepcopy(current["stages"][0])
    root_pin = manifest["read_only_prerequisites"][0]
    assert root["source_path"] == root_pin["path"] and pin(root) == pin(root_pin)
    assert tree(REPO, root_pin["source_commit"], [root_pin["path"]]) == {root_pin["path"]: root_pin["git_blob"]}
    peer_source = peer["source"]
    assert peer_source["path"] == PEER_PATH and peer_source["source_commit"] == PEER_COMMIT
    assert peer_source["read_only"] is True
    peer_raw = (REPO / PEER_PATH).read_bytes()
    assert fp(peer_raw) == pin(peer_source) == pin(readback)
    assert tree(REPO, PEER_COMMIT, [PEER_PATH]) == {PEER_PATH: peer_source["git_blob"]}
    original_quad = manifest["read_only_original_references"][0]
    assert readback["source_commit"] == PEER_COMMIT
    for key in ("id", "role", "path", "source_commit", "range", "bytes", "sha256", "git_blob", "contract_declarations"):
        assert readback["original"][key] == original_quad[key]
    at = readback["sole_inserted_marker_byte_offset"]
    assert at == 84 and peer_raw[at:at + 1] == b"!"
    assert fp(peer_raw[:at] + peer_raw[at + 1:]) == pin(original_quad)
    assert original_quad["sha256"] == pending["expected_original_sha256"]
    assert tree(REPO, original_quad["source_commit"], [original_quad["path"]]) == {original_quad["path"]: original_quad["git_blob"]}
    root_id = root["expected"]["problem"]
    root_ns = root["expected"]["theorem"].removesuffix(".main")
    quadrant_ns, intermediate_ns = root_ns + "_H4_R2", root_ns + "_H4_R2_H1_R1"
    assert peer["namespace"] == quadrant_ns and peer["target"] == root_ns + ".H4"
    assert peer["hypothesis_count"] == 2 and peer["imports"] == [root["module"]]
    quadrant = {"id": "quadrant", "path": PEER_PATH, **pin(peer_source),
                **{k: peer[k] for k in ("module", "imports", "theorem", "target", "hypothesis_count", "upstream_path")},
                "literal_type": peer["literal_type"]}
    all_rows = {**rows, "quadrant": quadrant}
    assert rows["intermediate"]["target"] == quadrant_ns + ".H1"
    stages = [root]
    for stage_id in ["quadrant", "intermediate", "leaf30", "leaf31", "leaf32"]:
        row = all_rows[stage_id]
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
    assert stages[1]["expected"]["problem"] == root_id + ".H4.R2"
    assert stages[2]["expected"]["problem"] == root_id + ".H4.R2.H1.R1"
    assert stages[1]["module"] == quadrant_ns.replace("OMA.", "OMAReductions.", 1)
    assert stages[2]["module"] == intermediate_ns.replace("OMA.", "OMAReductions.", 1)
    validation = []
    for ordinal, number in enumerate(range(30, 33), 1):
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
        if stage["id"] in all_rows:
            assert typ == all_rows[stage["id"]]["literal_type"]
        examples.append({"type": typ, "term": stage["expected"]["theorem"]})
    root_axioms = [root_ns + "." + name for name in ("main", "refuted_iff_raw", "trace_start", "trace_extend", "trace_finalize")]
    audits = [{"id": stage["id"], "module": "E107Group768OriginalAudit" + stage["id"][4:] + "_8738",
               "imports": [stage["module"]], "examples": copy.deepcopy(examples) + [
                   {"type": stage["expected"]["target"], "term": "OMA.solution"}],
               "axiom_names": root_axioms + [quadrant_ns + ".main", intermediate_ns + ".main", "OMA.solution"]}
              for stage in stages[3:]]
    audits.append({"id": "combined", "module": "E107Group768CombinedAudit8738", "imports": [close["module"]],
                   "examples": [{"type": r["target"], "term": r["theorem"]} for r in validation],
                   "axiom_names": [r["theorem"] for r in validation]})
    return stages, validation, audits


def workflow(raw, old, stages, validation):
    text = raw.decode().replace("Group366", "Group768").replace("group366", "group768").replace("-82f0", "-8738")
    text = text.replace("verification 82f0", "verification 8738")
    text = text.replace("verification/e107-reduced-9538/session-8738/canonical-packet/group768/gate", PREFIX + "/gate")
    text = text.replace(old["upstream"]["commit"], UPSTREAM)
    start = text.index("    paths:\n"); end = text.index("permissions:\n", start)
    paths = [PREFIX + "/gate/check.py", PREFIX + "/gate/request.json", LIVE] + [r["source_path"] for r in stages + validation]
    text = text[:start] + "    paths:\n" + "".join("      - '" + p + "'\n" for p in paths) + text[end:]
    start = text.index("          sparse-checkout: |\n"); end = text.index("      - name: Preserve the actual workflow", start)
    paths = [PREFIX + "/gate/", stages[0]["source_path"], PEER_PATH, SOURCES + "/", LIVE]
    text = text[:start] + "          sparse-checkout: |\n" + "".join("            /" + p + "\n" for p in paths) + text[end:]
    assert "Group366" not in text and "group366" not in text and "-82f0" not in text
    assert "permissions:\n  contents: read\n" in text and "timeout-minutes: 335" in text
    assert "if: always()" in text and "sudo fallocate -l 16G" in text
    assert set(re.findall(r"uses: (\S+)", raw.decode())) == set(re.findall(r"uses: (\S+)", text))
    def normalized(value):
        value = re.sub(r"    paths:\n[\s\S]*?(?=permissions:\n)", "    paths: <EXACT_SOURCE_PATHS>\n", value)
        a = value.index("          sparse-checkout: |\n"); b = value.index("      - name: Preserve the actual workflow", a)
        return value[:a] + "          sparse-checkout: <EXACT_DRIVER_PATHS>\n" + value[b:]
    inverse = text.replace("Group768", "Group366").replace("group768", "group366").replace("-8738", "-82f0")
    inverse = inverse.replace("verification 8738", "verification 82f0")
    inverse = inverse.replace("verification/e107-reduced-9538/session-82f0/group366/gate", BASE_PREFIX)
    inverse = inverse.replace(UPSTREAM, old["upstream"]["commit"])
    assert normalized(inverse) == normalized(raw.decode())
    return text.encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--upstream", type=Path, required=True)
    cli.add_argument("--source-checkpoint", required=True)
    cli.add_argument("--lint-review-sha256", required=True)
    cli.add_argument("--current-comparison-sha256", required=True)
    cli.add_argument("--enable-reviewed-request", action="store_true")
    args = cli.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}", args.source_checkpoint)
    assert all(re.fullmatch(r"[0-9a-f]{64}", x) for x in [args.lint_review_sha256, args.current_comparison_sha256])
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    assert all(fp(raw)["sha256"] == PINS[name] for name, raw in baseline.items())
    for name in ("check.py", "request.json", "e107-packet-group366-82f0.yml"):
        path = BASE_PREFIX + "/" + name
        assert tree(REPO, BASE_COMMIT, [path]) == {path: fp(baseline[name])["git_blob"]}
    h, static_changes = static_helpers(baseline["helper-source.py"])
    old, current = json.loads(baseline["request.json"]), json.loads(baseline["current-request.json"])
    assert current["upstream"]["commit"] == UPSTREAM and current["upstream"]["tools_tree"] == TOOLS
    for key in ("runtime", "canonical", "execution", "proof_source_cap_bytes"):
        assert current[key] == old[key]
    assert git(args.upstream, "rev-parse", "HEAD") == UPSTREAM
    assert git(args.upstream, "rev-parse", "HEAD:tools") == TOOLS
    trusted = current["upstream"]["trusted_files"]
    assert len(trusted) == 103 and len(current["canonical"]) == 6
    assert tree(args.upstream, "HEAD", ["tools"]) == {r["path"]: r["git_blob"] for r in trusted if r["path"].startswith("tools/")}
    assert tree(args.upstream, "HEAD", [r["path"] for r in trusted + current["canonical"]]) == {r["path"]: r["git_blob"] for r in trusted + current["canonical"]}
    for row in trusted:
        assert fp((args.upstream / row["path"]).read_bytes()) == pin(row)
    claim_raw = (REPO / PREFIX / "claim.json").read_bytes()
    manifest_raw = (REPO / PREFIX / "source-manifest.json").read_bytes()
    assert fp(claim_raw)["sha256"] == CLAIM_SHA256 and fp(manifest_raw)["sha256"] == MANIFEST_SHA256
    assert tree(REPO, CLAIM, [PREFIX + "/claim.json"]) == {PREFIX + "/claim.json": fp(claim_raw)["git_blob"]}
    assert tree(REPO, args.source_checkpoint, [PREFIX + "/source-manifest.json"]) == {PREFIX + "/source-manifest.json": fp(manifest_raw)["git_blob"]}
    evidence_paths = {
        "independent-source-review.json": (REPO / PREFIX / "source-review/review.json", SOURCE_REVIEW_SHA256),
        "peer-quadrant-review.json": (REPO / PREFIX / "source-review/peer-quadrant/review.json", PEER_REVIEW_SHA256),
        "peer-quadrant-readback.json": (REPO / PREFIX / "provenance/peer-quadrant-native-readback.json", PEER_READBACK_SHA256),
        "current-input-comparison.json": (REPO.parent / "audit/group768-upstream-current-8738.json", args.current_comparison_sha256),
    }
    evidence = {}
    for name, (path, digest) in evidence_paths.items():
        raw = path.read_bytes(); assert fp(raw)["sha256"] == digest
        evidence[name] = json.loads(raw); put(name, raw)
    reviewed, peer, readback = [evidence[n] for n in ("independent-source-review.json", "peer-quadrant-review.json", "peer-quadrant-readback.json")]
    assert reviewed["status"] == "OWNED_SOURCE_REVIEW_PASS_PEER_QUADRANT_BINDING_SEPARATE"
    assert reviewed["source_manifest"] == fp(manifest_raw) and reviewed["claim_commit"] == CLAIM
    assert reviewed["case_count"] == 115 and reviewed["all_three_original_premises_supplied_in_order"] is True
    assert reviewed["stock_hypothesis_counts"] == [4, 2, 3, 0, 0, 0]
    assert peer["status"] == "PEER_QUADRANT_SOURCE_REVIEW_PASS_CURRENT_LINT_PENDING"
    assert peer["source_manifest"] == fp(manifest_raw) and peer["exact_byte_inverse"] is True
    assert peer["all_original_proof_certificate_credit_and_public_declaration_bytes_preserved"] is True
    assert peer["ownership_transferred"] is False and peer["kernel_acceptance_claimed"] is False
    assert readback["status"] == "PASS_IMMUTABLE_PEER_QUADRANT_NATIVE_READBACK_EXACT_MARKER_INVERSE"
    comparison = evidence["current-input-comparison.json"]
    assert comparison["old_commit"] == UPSTREAM and comparison["trusted_files_compared"] == 109
    assert re.fullmatch(r"[0-9a-f]{40}", comparison["new_commit"])
    assert comparison["changed_files"] == [] and comparison["all_bound_inputs_identical"] is True
    assert comparison["tools_tree_before"] == comparison["tools_tree_after"] == TOOLS
    claim, manifest = json.loads(claim_raw), json.loads(manifest_raw)
    stages, validation, audits = source_request(current, manifest, claim, peer, readback, args.source_checkpoint)
    assert not tree(args.upstream, "HEAD", [r["path"] for r in stages]), "A candidate already exists on the pinned upstream"
    root_review = json.loads(baseline["peer-root-review.json"])
    assert root_review["literal_main_type"] == audits[0]["examples"][0]["type"]
    assert pin(root_review["source"]) == pin(stages[0])
    request = copy.deepcopy(current)
    request.update(schema="e107-group768-stock-native-v1", session=SESSION, claim_commit=CLAIM,
                   enabled=args.enable_reviewed_request, scope=SCOPE, stages=stages,
                   validation_sources=validation, audits=audits, workflow_path=LIVE,
                   native_seed_stock_stage="leaf32")
    root_execution = request["root_prerequisite"]["first_required_execution"]
    assert root_execution.count("Group512 checks") == 1
    request["root_prerequisite"]["first_required_execution"] = root_execution.replace("Group512 checks", "Group768 checks")
    request["peer_quadrant_prerequisite"] = {
        "status": "IMMUTABLE_PEER_SOURCE_BOUND_FIRST_QUADRANT_STOCK_CHECK_REQUIRED",
        "source": peer["source"], "owner": peer["peer_owner"], "scope": peer["peer_scope"],
        "review": {"path": PREFIX + "/gate/peer-quadrant-review.json", **fp((GATE / "peer-quadrant-review.json").read_bytes())},
        "native_readback": {"path": PREFIX + "/gate/peer-quadrant-readback.json", **fp((GATE / "peer-quadrant-readback.json").read_bytes())},
        "exact_literal_type": peer["literal_type"], "hypothesis_count": 2,
        "historical_pending_manifest_preserved": True, "source_edit_or_claim_transfer": False,
        "prior_Lean_or_kernel_acceptance_inferred": False, "both_quadrant_premises_discharged": False,
    }
    request["provenance"]["group768"] = {
        "session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
        "source_manifest": {"path": PREFIX + "/source-manifest.json", **fp(manifest_raw)},
        "claim": {"path": PREFIX + "/claim.json", **fp(claim_raw)},
        "independent_source_review": {"path": PREFIX + "/gate/independent-source-review.json", **fp((GATE / "independent-source-review.json").read_bytes())},
        "accepted_group366_gate_commit": BASE_COMMIT, "accepted_group366_run": 48946068089,
        "accepted_group366_artifact": 16606333619, "baseline_pins": PINS,
        "original_source_commit": manifest["original_source_commit"], "original_bank_checkpoint": manifest["original_bank_checkpoint"],
        "historical_read_only_prerequisites": manifest["read_only_prerequisites"],
        "resolved_peer_quadrant": request["peer_quadrant_prerequisite"],
        "original_leaf_intervals": [[768, 793], [793, 823], [823, 883]],
        "conditional_quadrant_interval": [768, 990], "conditional_quadrant_hypothesis_count": 2,
        "closed_interval": [768, 883], "only_closed_target": stages[2]["expected"]["target"],
        "other_quadrant_premises_not_discharged": [[883, 990]],
        "owned_source_changes": "Four original files add only one module-doc marker byte each; three wrappers insert exactly64 namespace bytes; closure applies the unchanged three-premise reducer to the three exact wrapper solutions.",
        "peer_sources_read_only": True, "all_original_credits_preserved": True, "inventories": INVENTORIES,
        "full_quadrant_proved": False, "all_990_proved": False, "registered_H2_proved": False,
        "publication_scope_claimed": False, "fresh_then_current_upstream_check_required_before_submission": True,
        "current_upstream_input_comparison": {"path": PREFIX + "/gate/current-input-comparison.json", **fp((GATE / "current-input-comparison.json").read_bytes()),
            "observed_commit": comparison["new_commit"], "all_109_inputs_and_complete_tools_tree_identical": True},
    }
    for key in ("runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"):
        assert request[key] == current[key]
    for key, value in current["provenance"].items():
        assert request["provenance"][key] == value
    assert [r["hypothesis_count"] for r in stages] == [4, 2, 3, 0, 0, 0]
    assert len(stages + validation) == 10 and len(audits) == 4
    assert sum(len(r["examples"]) for r in audits) == 16 and sum(len(r["axiom_names"]) for r in audits) == 28
    assert len(stages) + 2 * (len(stages + validation) + len(audits)) == 34
    driver, changes, unchanged = make_driver(baseline["check.py"], h)
    request_raw = enc(request)
    draft = workflow(baseline["e107-packet-group366-82f0.yml"], old, stages, validation)
    assert not (REPO / LIVE).exists(), "Do not regenerate a live workflow"
    contracts = h["source_contracts"](stages, validation)
    tests = h["closure_tests"](driver, request)
    tests.update(driver_sha256=fp(driver)["sha256"], request_sha256=fp(request_raw)["sha256"])
    lint_dir = REPO / PREFIX / "source-review/current-lint"
    lint_raw = (lint_dir / "review.json").read_bytes()
    assert fp(lint_raw)["sha256"] == args.lint_review_sha256
    lint = json.loads(lint_raw)
    assert lint["status"] == "CURRENT_STATIC_LINT_PASS" and lint["upstream_pin"] == UPSTREAM
    assert lint["source_manifest_sha256"] == MANIFEST_SHA256
    all_inputs = {r["path"]: r for r in trusted + current["canonical"]}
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
    put("current-lint/review.json", lint_raw); put("current-lint/reviewed-preflight.py", lint_script)
    put("check.py", driver); put("request.json", request_raw); put("e107-packet-group768-8738.yml", draft)
    put("source-contract-review.json", enc(contracts)); put("import-closure-tests.json", enc(tests))
    report = {"status": "INACTIVE_GROUP768_GATE_STATIC_PREPARATION", "session": SESSION,
              "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
              "source_manifest": {"path": PREFIX + "/source-manifest.json", **fp(manifest_raw)},
              "peer_quadrant_source_checkpoint": PEER_COMMIT, "historical_manifest_preserved": True,
              "accepted_baseline_commit": BASE_COMMIT, "baseline_pins": PINS,
              "driver": {**fp(driver), "reversible_exact_changes": changes, "inverse_restores_baseline_bytes": True,
                         "all_17_helper_bodies_byte_identical": True, "python_ast_parsed": True,
                         "helper_body_sha256": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in sorted(unchanged.items())}},
              "bounded_static_helper_adaptations": static_changes,
              "request": {**fp(request_raw), "enabled": request["enabled"],
                          "unchanged_current_blocks": ["runtime", "canonical", "upstream", "execution", "proof_source_cap_bytes"],
                          "historical_provenance_preserved": True, "stock_checker_modified": False},
              "workflow": {**fp(draft), "live_path": LIVE, "live_path_absent": True,
                           "all_actions_resources_permissions_timeouts_and_always_upload_unchanged": True},
              "inventories": INVENTORIES, "hypothesis_counts": [4, 2, 3, 0, 0, 0],
              "source_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"]} for r in stages + validation],
              "audit_dag": [{"id": r["id"], "module": r["module"], "imports": r["imports"],
                            "types": len(r["examples"]), "axiom_reports": len(r["axiom_names"])} for r in audits],
              "static_lint_receipt": {"path": PREFIX + "/gate/current-lint/review.json", **fp(lint_raw)},
              "only_closed_interval": [768, 883], "only_closed_target": stages[2]["expected"]["target"],
              "full_quadrant_proved": False, "all_990_proved": False, "registered_H2_proved": False,
              "new_Lean_execution": False, "new_CI_run": None, "publication_performed": False,
              "activation_prerequisites": ["Independent exact gate review", "Reviewed enabled request preparation",
                  "Coordinator-approved single steward activation", "Actual-run-bound artifact authentication"]}
    put("adaptation-review.json", enc(report))
    patch = []
    for name, after in (("check.py", driver), ("request.json", request_raw), ("e107-packet-group366-82f0.yml", draft)):
        patch.extend(difflib.unified_diff(baseline[name].decode().splitlines(True), after.decode().splitlines(True),
                     fromfile="baseline/" + name, tofile=name.replace("group366-82f0", "group768-8738")))
    put("adaptation.patch", "".join(patch).encode())
    paths = sorted(p for p in GATE.rglob("*") if p.is_file() and p != GATE / "staging-manifest.json")
    assert not any("__pycache__" in p.parts for p in paths)
    staging = {"session": SESSION, "claim_commit": CLAIM, "source_checkpoint": args.source_checkpoint,
               "peer_quadrant_source_checkpoint": PEER_COMMIT, "status": "INACTIVE_UNCOMPILED_GROUP768_GATE",
               "request_enabled": request["enabled"],
               "files": [{"path": p.relative_to(REPO).as_posix(), **fp(p.read_bytes())} for p in paths],
               "bound_stock_sources": stages, "bound_validation_sources": validation,
               "live_workflow_included": False, "activation_owner": "coordinator and shared-branch Git steward"}
    put("staging-manifest.json", enc(staging))
    print(json.dumps({"driver": fp(driver), "request": fp(request_raw), "workflow": fp(draft),
                      "review": fp(enc(report)), "manifest": fp(enc(staging)), "files": len(paths),
                      "unchanged_helpers": len(unchanged), "bounded_tests": len(tests["tests"]),
                      "source_contracts": contracts["source_count"], "inventories": INVENTORIES,
                      "new_Lean_or_CI_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
