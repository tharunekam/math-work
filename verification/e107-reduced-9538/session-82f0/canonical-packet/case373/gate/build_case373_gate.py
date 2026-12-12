#!/usr/bin/env python3
"""Reproduce the inactive scoped Case373 gate. Does not run Lean, Git, or CI."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json

GATE = Path(__file__).resolve().parent
REPO = GATE.parents[5]
SESSION = "sess-20261211-2255-82f0"
CLAIM = "4ef5ed8f2cc297a157873d01b5d00059ccdeac55"
BASE_CHECKPOINT = "9f7e98d2100c42d11d0a9d4808d77d4e8ab890b7"
PREFIX = "verification/e107-reduced-9538/session-82f0/canonical-packet/case373"
LIVE = ".github/workflows/e107-packet-case373-82f0.yml"
PINS = {
    "check.py": "e9bea0a07764780b85854a32551d74aed32fd4b46ad42f35c4a94c93656931e6",
    "request.json": "ab75bda134a7c84eadb2f94734573efd190ff629e23cea8e2875e14f83810316",
    "e107-packet-case255-82f0.yml": "4d7969dca631e29cb9a7fae72fe04e98136dfff6440a4762fa2f2b2e66156957",
    "source-manifest.reference.json": "d7aa54f2ded720e4b9a18b2f5042006c090507c97bbfa52a674ae83ff45aa1b6",
}
SOURCE_SHAS = {
    "quadrant": "515a5c39f306e3d02c6e28c15a724c78b9970126afb724c20f0b3b988e188386",
    "intermediate": "6afc58b4d4b55da7d2bad369bf4dd1e49a19269afde61febdbeb7302c1e2cf4f",
    "leaf": "36743a90d34295d2f0fa1fe9b1b1cdd4fccd6c1399b2b74a300aaf1fa978e9b2",
}
SCOPE = (
    "Exact Case373 genuine canonical four-stage chain: root range reduction, "
    "[256,512) quadrant reduction, [366,376) intermediate reduction, and the "
    "[373,376) leaf. Only cases373,374,375 are closed; the other ancestor "
    "premises remain explicit. This is not the complete52-file/990-case packet or full problem."
)


def fp(raw):
    return {
        "bytes": len(raw),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def rel(path):
    return path.relative_to(REPO).as_posix()


def enc(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def put(name, raw):
    (GATE / name).write_bytes(raw)


def replacements(raw, rows):
    records = []
    for label, old, new, count in rows:
        a, b = old.encode(), new.encode()
        assert raw.count(a) == count, (label, raw.count(a), count)
        records.append({"label": label, "old": old, "new": new, "occurrences": count})
        raw = raw.replace(a, b)
    return raw, records


def inverse(raw, rows):
    for _, old, new, _ in reversed(rows):
        raw = raw.replace(new.encode(), old.encode())
    return raw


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


def nested_helpers(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.walk(ast.parse(text))
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name != "main"}


def main():
    baseline = {name: (GATE / "baseline" / name).read_bytes() for name in PINS}
    for name, raw in baseline.items():
        assert fp(raw)["sha256"] == PINS[name]
    old = json.loads(baseline["request.json"])
    assert enc(old) == baseline["request.json"]
    source_rows = json.loads(baseline["source-manifest.reference.json"])["files"]
    originals = {row["id"]: row for row in source_rows}
    driver_changes = [
        ("scoped schema and descriptive case label", "case255", "case373", 4),
        ("scoped result case label", "Case255", "Case373", 1),
        ("three-case leaf result wording", "singleton leaf", "three-case leaf", 1),
    ]
    driver, driver_diff = replacements(baseline["check.py"], driver_changes)
    assert inverse(driver, driver_changes) == baseline["check.py"]
    ast.parse(driver.decode())
    helpers_old = nested_helpers(baseline["check.py"].decode())
    helpers_new = nested_helpers(driver.decode())
    assert helpers_old == helpers_new and len(helpers_old) == 16
    workflow_changes = [
        ("gate/schema/workflow/artifact/swap routing", "case255", "case373", 15),
        ("source-directory and descriptive case label", "Case255", "Case373", 6),
    ]
    workflow, workflow_diff = replacements(baseline["e107-packet-case255-82f0.yml"], workflow_changes)
    assert inverse(workflow, workflow_changes) == baseline["e107-packet-case255-82f0.yml"]
    assert not (REPO / LIVE).exists(), "Live workflow must remain absent during draft construction"
    request = copy.deepcopy(old)
    request.update(schema="e107-case373-stock-native-v1", claim_commit=CLAIM, scope=SCOPE, workflow_path=LIVE)
    root = copy.deepcopy(old["stages"][0])
    root_bytes = (REPO / root["source_path"]).read_bytes()
    assert fp(root_bytes) == {key: root[key] for key in ("bytes", "git_blob", "sha256")}
    assert root["sha256"] == "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"
    stages, bound = [root], []
    for ident, original_id, title in [
        ("quadrant", "reduction03", "Quadrant"),
        ("intermediate", "reduction05", "Intermediate"),
        ("leaf", "leaf12", "Leaf"),
    ]:
        row = originals[original_id]
        path = "lemmas/E107Session82f0/PacketSmoke/Case373/" + title + ".lean"
        raw = (REPO / path).read_bytes()
        pin = fp(raw)
        assert pin["sha256"] == SOURCE_SHAS[ident] and raw.count(b"/-!") == 1
        restored = raw.replace(b"/-!", b"/-", 1)
        assert fp(restored) == {key: row[key] for key in ("bytes", "git_blob", "sha256")}
        module = row["module"] if row["kind"] == "reduction" else "E107Case373Leaf82f0"
        expected = {
            "type": "reduction" if row["kind"] == "reduction" else "step",
            "problem": row["path"].split("/", 1)[1][:-5], "theorem": row["theorem"],
            "imports": row["imports"][0], "target": row["target"], "verdict": "accepted",
            "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound",
        }
        if row["kind"] == "reduction":
            expected["module"] = module
        stages.append({"id": ident, "path": row["path"], "source_path": path, **pin,
                       "module": module, "imports": row["imports"],
                       "hypothesis_count": row["hypothesis_count"], "expected": expected})
        bound.append({"id": ident, "original_id": original_id, "original_source_path": row["source_path"],
                      "original": fp(restored), "source_path": path, "actual": pin,
                      "range_half_open": row["range"], "inserted_byte": "!",
                      "inserted_byte_offset": raw.index(b"/-!") + 2,
                      "exact_original_recovered_by_marker_inverse": True})
    request["stages"] = stages
    examples = [copy.deepcopy(old["audit"]["examples"][0])]
    for row in stages[1:]:
        namespace = row["module"].replace("OMAReductions.", "OMA.", 1)
        premises = [namespace + ".H" + str(i) for i in range(1, row["hypothesis_count"] + 1)]
        examples.append({"type": " → ".join(premises + [row["expected"]["target"]]),
                         "term": row["expected"]["theorem"]})
    audit_names = old["audit"]["axiom_names"][:5] + [r["expected"]["theorem"] for r in stages[1:]]
    assert len(audit_names) == len(set(audit_names)) == 8
    request["audit"] = {"module": "E107Case373Audit82f0", "examples": examples, "axiom_names": audit_names}
    request["provenance"]["case373_chain"] = {
        "session": SESSION, "claim_commit": CLAIM, "baseline_case255_checkpoint": BASE_CHECKPOINT,
        "baseline_case255_driver_sha256": PINS["check.py"],
        "baseline_case255_request_sha256": PINS["request.json"],
        "baseline_case255_workflow_sha256": PINS["e107-packet-case255-82f0.yml"],
        "case255_worker": "e18f03d7f0dd441784fff76e864e0a0c4126fc1f", "case255_run": 48941261611,
        "case255_gates_must_be_authenticated_before_activation": True,
        "case255_acceptance_claimed_by_this_request": False,
        "root_source_read_only": True,
        "prototype_acceptance": copy.deepcopy(old["provenance"]["case255_chain"]["prototype_acceptance"]),
        "full_packet_source_snapshot": "b6e1c930043bbd5dbd883a7db46735e5ce6b2135",
        "full_packet_original_owner": "sess-20261211-2304-n2xr",
        "original_source_manifest_sha256": PINS["source-manifest.reference.json"],
        "case373_preflight_report_sha256": "a5c92d0caafd7412fcc2d57708304254a6dd2204a057ef6f6e8ffec38afdc5a8",
        "source_change": "Only the three descendant leading credit-block markers gain !; root and every mathematical/source-credit byte otherwise remain unchanged.",
        "closed_case_interval": [373, 376], "closed_case_indices": [373, 374, 375],
        "source_trace_inventory": {"trace_extend": 68, "trace_finalize": 3, "decide_kernel_goals": 71,
                                   "trace_words": 2119, "packed_table_chunks": 35},
        "complete_990_scope_claimed": False, "registered_H2_proved": False, "publication_scope_claimed": False,
    }
    for key in ["enabled", "session", "upstream", "runtime", "canonical", "execution"]:
        assert request[key] == old[key]
    for key, value in old["provenance"].items():
        assert request["provenance"][key] == value
    assert request["stages"][0] == old["stages"][0]
    assert [r["id"] for r in stages] == ["root", "quadrant", "intermediate", "leaf"]
    assert [r["hypothesis_count"] for r in stages] == [4, 4, 3, 0]
    assert [r["expected"]["type"] for r in stages] == ["reduction", "reduction", "reduction", "step"]
    assert all(stages[i]["imports"] == [stages[i-1]["module"]] for i in range(1, 4))
    assert len(request["canonical"]) == 6 and len(request["upstream"]["trusted_files"]) == 98
    assert len(request["audit"]["examples"]) == 4
    request_bytes = enc(request)
    repair = REPO / PREFIX / "source-repair/repair.json"
    assert fp(repair.read_bytes())["sha256"] == "8b149a9bf6e5d462b512d8cb892170daaaca62133bd4a888b7d3baf9cb0365ab"
    put("check.py", driver)
    put("request.json", request_bytes)
    put("e107-packet-case373-82f0.yml", workflow)
    helper_bindings = [{"name": name, "sha256": hashlib.sha256(source.encode()).hexdigest()}
                       for name, source in sorted(helpers_old.items())]
    report = {
        "session": SESSION, "claim_commit": CLAIM, "status": "INACTIVE_CASE373_GATE_FOR_INDEPENDENT_REVIEW",
        "baseline_checkpoint": BASE_CHECKPOINT,
        "baseline_control_files": [{"path": rel(GATE / "baseline" / name), **fp(raw)}
                                   for name, raw in baseline.items()],
        "driver": {"path": rel(GATE / "check.py"), **fp(driver), "exact_substitutions": driver_diff,
                   "inverse_restores_case255": True, "python_ast_parsed": True,
                   "all_helpers_byte_identical": helper_bindings,
                   "all_four_stage_inventory_and_execution_logic_unchanged": True},
        "workflow": {"draft_path": rel(GATE / "e107-packet-case373-82f0.yml"), "intended_live_path": LIVE,
                     **fp(workflow), "exact_substitutions": workflow_diff, "inverse_restores_case255": True,
                     "live_path_absent": True,
                     "pins_permissions_resources_timeouts_and_always_upload_unchanged": True},
        "request": {"path": rel(GATE / "request.json"), **fp(request_bytes), "json_diff": changed(old, request),
                    "unchanged_blocks": ["enabled", "session", "upstream", "runtime", "canonical", "execution"],
                    "root_stage_byte_bindings_and_contract_unchanged": True, "historical_provenance_preserved": True},
        "source_repair_manifest": {"path": rel(repair), **fp(repair.read_bytes())},
        "descendant_sources": bound,
        "inventory": {"stage_ids": [r["id"] for r in stages],
                      "source_kinds": [r["expected"]["type"] for r in stages],
                      "hypothesis_counts": [4, 4, 3, 0], "stock_checks": 4,
                      "strict_compiler_fresh_kernel_pairs": 5, "ordered_axiom_reports": 8,
                      "public_type_examples": 4, "raw_commands_if_complete": 14,
                      "canonical_ancestors": 6, "trusted_upstream_files": 98},
        "linear_ancestor_rule_validated": True,
        "scope": "Only cases373,374,375 close; root/quadrant/intermediate reductions keep all other explicit premises.",
        "activation_requirements": ["Authenticated complete Case25548941261611 PASS",
                                    "Independent source/gate/type/scope review",
                                    "Coordinator immutable source/request readback and explicit activation"],
        "case255_acceptance_claimed": False, "new_Lean_execution": False, "new_CI_run": None,
        "all_990_canonical_leaves_proved": False, "registered_H2_proved": False,
        "root_problem_proved": False, "publication_performed": False,
    }
    put("adaptation-review.json", enc(report))
    diff = []
    for old_name, new_name, raw in [("check.py", "check.py", driver), ("request.json", "request.json", request_bytes),
                                   ("e107-packet-case255-82f0.yml", "e107-packet-case373-82f0.yml", workflow)]:
        diff.extend(difflib.unified_diff(baseline[old_name].decode().splitlines(True), raw.decode().splitlines(True),
                                        fromfile="baseline/" + old_name, tofile=new_name))
    put("adaptation.patch", "".join(diff).encode())
    files = ["baseline/" + name for name in PINS] + ["check.py", "request.json", "e107-packet-case373-82f0.yml",
             "adaptation-review.json", "adaptation.patch", "build_case373_gate.py", "README.md"]
    put("staging-manifest.json", enc({"session": SESSION, "claim_commit": CLAIM,
        "status": "INACTIVE_UNCOMPILED_BOUNDED_FOUR_STAGE_GATE",
        "files": [{"path": rel(GATE / name), **fp((GATE / name).read_bytes())} for name in files],
        "bound_root": root, "bound_descendants": bound, "live_workflow_included": False,
        "activation_owner": "/root/lean_runtime"}))
    print(json.dumps({"driver": fp(driver), "request": fp(request_bytes), "workflow": fp(workflow),
                      "review": fp((GATE / "adaptation-review.json").read_bytes()),
                      "manifest": fp((GATE / "staging-manifest.json").read_bytes()),
                      "file_count": len(files), "helpers_preserved": len(helper_bindings), "new_runs": 0}, indent=2))


if __name__ == "__main__":
    main()
