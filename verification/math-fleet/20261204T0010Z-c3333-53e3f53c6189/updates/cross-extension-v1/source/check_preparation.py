#!/usr/bin/env python3
"""Read-only inventory and allocation check for the uncompiled extension design."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PINS = {
    "c3333-weighted-network-review-v2/MANIFEST.json": "534ad23412b23dd96f76262e378d319f5ebdaafa72da524ad41b01319c8cda6b",
    "c3333-weighted-network-review-v2/WeightedNetwork35Review.lean": "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730",
    "c3333-weighted-network-review-v2/cross-gates.jsonl": "c5769e337b87690f1f51a5292246afab30b1471190c950618ccbd662fb4ea098",
    "c3333-weighted-network-review-v2/cross-network.json": "b55cd85e99bf53e23f165320f32606132129cf4bd31b334a3a76438db8dc9544",
    "c3333-counter-network-review/gates.jsonl": "5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f",
    "c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean": "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db",
    "bridge-observations/47267141299/recovered/research-helper-receipt.json": "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
    "c3333-weighted-network-review-v2/reference/actual-weighted-v1-failure-receipt.json": "113815e1f53cf1d13b117bfdf95d81ba2cf6f0eabb4e3a15c474e3900f142258",
}
SOURCE_SHA = "8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc"
THEOREMS = ["positive_literal", "writeFresh_sum", "writeFresh_carry", "writeFresh_old",
            "writeFresh_literal", "writeFresh_formula", "half_fresh_extension",
            "full_fresh_extension", "seven_bits_three_iff"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    raw = {name: (ROOT / name).read_bytes() for name in PINS}
    assert {name: sha(data) for name, data in raw.items()} == PINS
    manifest = json.loads(raw["c3333-weighted-network-review-v2/MANIFEST.json"])
    for row in manifest["files"]:
        data = (ROOT / "c3333-weighted-network-review-v2" / row["path"]).read_bytes()
        assert len(data) == row["bytes"] and sha(data) == row["sha256"]
    selected = [json.loads(line) for line in raw["c3333-weighted-network-review-v2/cross-gates.jsonl"].splitlines()]
    ledger = [json.loads(line) for line in raw["c3333-counter-network-review/gates.jsonl"].splitlines()]
    assert selected == ledger[:66] and len(selected) == 66
    assert Counter(g["kind"] for g in selected) == {"full": 62, "half": 4}
    outputs = []
    for j, gate in enumerate(selected):
        bound = 9150 + 2*j
        assert gate["network_index"] == 0 and gate["gate_index"] == j
        assert gate["allocator_before"] == bound
        assert gate["allocator_after"] == bound + 2
        assert [gate["sum_output"], gate["carry_output"]] == [bound + 1, bound + 2]
        assert len(gate["inputs"]) == (3 if gate["kind"] == "full" else 2)
        assert all(0 < abs(lit) <= bound for lit in gate["inputs"])
        outputs += [gate["sum_output"], gate["carry_output"]]
    assert outputs == list(range(9151, 9283))
    network = json.loads(raw["c3333-weighted-network-review-v2/cross-network.json"])
    assert network["initial_signed_literals"] == list(range(1082, 1151))
    assert all(abs(lit) <= 9150 for lit in network["initial_signed_literals"])
    assert network["output_bits_low_to_high"] == [9217, 9251, 9267, 9275, 9279, 9281, 9282]
    assert network["exact_units"] == [[9217], [9251], [-9267], [-9275], [-9279], [-9281], [-9282]]
    receipt = json.loads(raw["bridge-observations/47267141299/recovered/research-helper-receipt.json"])
    assert receipt["helper_check_passed"] is True
    assert receipt["module_count"] == 5 and receipt["theorem_count"] == 54
    module = next(m for m in receipt["compile_ledger"]["modules"] if m["module"] == "SignedGateAssembly35Review")
    assert module["kernel_compile_success"] is True
    assert module["source_sha256"] == PINS["c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean"]
    source = (HERE / "CrossExtension35Review.lean").read_bytes()
    assert len(source) == 6588 and sha(source) == SOURCE_SHA
    text = source.decode()
    assert re.findall(r"^theorem (\w+)", text, re.M) == THEOREMS
    assert re.findall(r"^#print axioms (\w+)", text, re.M) == THEOREMS
    assert re.findall(r"^import ([^\n]+)", text, re.M) == ["SignedGateAssembly35Review"]
    code = re.sub(r"/-[\s\S]*?-/", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_tac|set_option)\b", code)
    assert not re.search(r"\bvariable\b", code)
    previous = (HERE / "reference/CrossExtension35Review.v1.lean").read_bytes()
    assert len(previous) == 6798 and sha(previous) == "d162894d72ae5a1e1198ef2f1ead64a883fa7c7cac331a5c23f7d9ba5097152d"
    previous_text = previous.decode()
    comments = list(re.finditer(r"/-[\s\S]*?-/", previous_text))
    previous_code = re.sub(r"/-[\s\S]*?-/", lambda m: " " * len(m[0]), previous_text)
    assert not re.search(r"\bidx\b", previous_code)
    edits = [m for m in re.finditer(r"\bvariable\b", previous_text)
             if not any(c.start() <= m.start() < c.end() for c in comments)]
    revised = previous_text
    for match in reversed(edits):
        revised = revised[:match.start()] + "idx" + revised[match.end():]
    assert len(edits) == 42 and revised == text
    assert re.findall(r"/-[\s\S]*?-/", previous_text) == re.findall(r"/-[\s\S]*?-/", text)
    previous_manifest = (HERE / "reference/extension-v1-MANIFEST.json").read_bytes()
    assert sha(previous_manifest) == "24cb9983ae29cd44babe6d293083ef1bb05de945b46b7cbb195468e442fc6f15"
    repair = json.loads((HERE / "REPAIR.json").read_text())
    assert repair["source_sha256"] == SOURCE_SHA and repair["source_bytes"] == len(source)
    assert repair["code_token_replacements"] == 42
    assert repair["affected_original_lines"] == sorted({previous_text[:m.start()].count("\n") + 1 for m in edits})
    assert repair["all_nine_statements_and_proofs_unchanged_except_alpha_rename"] is True
    failure = json.loads(raw["c3333-weighted-network-review-v2/reference/actual-weighted-v1-failure-receipt.json"])
    assert failure["helper_check_passed"] is False
    assert failure["evidence_commit"] == "f1880e92b3cf549c1e68fd2dd20cb25f9625646b"
    failed_module = failure["compile_ledger"]["modules"][-1]
    assert failed_module["module"] == "WeightedNetwork35Review"
    assert failed_module["compiler_errors"][0]["data"] == "unexpected token 'variable'; expected '_' or identifier"
    api = ROOT / "c3333-signed-gate-assembly-review-v2/reference/Std-Sat-CNF-Basic.lean"
    api_bytes = api.read_bytes()
    assert "theorem eval_congr (a1 a2 : α → Bool) (f : CNF α) (hw : ∀ v, VarMem v f → a1 v = a2 v)" in api_bytes.decode()
    assert {name: sha((ROOT / name).read_bytes()) for name in PINS} == PINS
    report = {
        "kind": "bounded_uncompiled_extension_allocation_and_inventory_check",
        "preparation_revision": 2,
        "passed": True, "source": "CrossExtension35Review.lean", "source_bytes": len(source),
        "source_sha256": SOURCE_SHA, "imports": ["SignedGateAssembly35Review"],
        "theorems": ["Packing35.CrossExtensionReview." + n for n in THEOREMS],
        "theorem_count": 9, "actual_gate_count": 66, "first_bound": 9150, "final_bound": 9282,
        "all_input_ids_already_allocated": True, "all_outputs_exact_next_pair": True,
        "fresh_output_ids_exactly": [9151, 9282], "boundary_input_ids": [1082, 1150],
        "boundary_input_count": 69, "original_boundary_id_limit": 9150,
        "original_pinned_sources_unchanged": True,
        "only_source_change_is_capture_free_identifier_rename": True,
        "renamed_code_tokens": 42,
        "all_comments_and_other_code_bytes_preserved": True,
        "pinned_sources": [{"path": name, "bytes": len(raw[name]), "sha256": pin} for name, pin in PINS.items()],
        "cached_api_source": {"path": str(api.relative_to(ROOT)), "bytes": len(api_bytes), "sha256": sha(api_bytes)},
        "generic_source_independently_reviewed": False,
        "concrete_66_step_fold_implemented": False,
        "allocation_and_support_bounds_kernel_checked": False,
        "weighted_source_result_assumed": False, "lean_executed": False,
        "network_accessed": False, "solver_used": False, "sampled_assignments": False,
        "new_modules_kernel_checked": False, "official_checked": False,
        "full_root_accepted": False, "publication_ready": False,
        "state_control_or_target_lease_changed": False,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
