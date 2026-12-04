#!/usr/bin/env python3
"""Check-only source/data/provenance audit; never a Lean acceptance receipt."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import os
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = "CrossFold35Review.lean"
SOURCE_SHA = "b39f734c8a527510a1dca690774eeda7292a20b357edabe24f6c5568f5cc8735"
SOURCE_BYTES = 10994
IMPORTS = ["CrossExtension35Review", "WeightedNetwork35Review"]
THEOREMS = [
    "fresh_gate_support", "extendGate_sound", "gate_truth_preserved",
    "extendGates_invariant", "freshSequence_take", "cross_allocation_certificate",
    "cross_prefix_invariant", "cross_extend_old", "cross_extend_gates",
    "cross_extend_input", "cross_units_of_value_three", "cross_extend_exact_three",
    "cross_auxiliary_extension",
]
DEFINITIONS = ["gateIdsBelow", "freshGate", "freshSequence", "extendGate",
               "extendGates", "crossPrefix", "crossExtend"]
PINS = {
    "c3333-cross-extension-preparation-v2/MANIFEST.json": "62701b5064947a12dfdd1e80630733fd7f8f377a455e69e40fdf27987a9513b9",
    "c3333-cross-extension-preparation-v2/CrossExtension35Review.lean": "8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc",
    "CROSS-EXTENSION-PREPARATION-V2-SOURCE-REVIEW.json": "d508aa57e66bfbe2e31d566a9907f1336d523b3ce1008508c1021868746329cf",
    "c3333-weighted-network-review-v2/MANIFEST.json": "534ad23412b23dd96f76262e378d319f5ebdaafa72da524ad41b01319c8cda6b",
    "c3333-weighted-network-review-v2/WeightedNetwork35Review.lean": "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730",
    "c3333-weighted-network-review-v2/cross-gates.jsonl": "c5769e337b87690f1f51a5292246afab30b1471190c950618ccbd662fb4ea098",
    "c3333-weighted-network-review-v2/cross-network.json": "b55cd85e99bf53e23f165320f32606132129cf4bd31b334a3a76438db8dc9544",
    "c3333-weighted-network-review-v2/cross-clause-block.cnf": "dc87820bd968b9aa16b1a383e68e5ad6ce463642645404636503915e6be778fc",
    "c3333-counter-network-review/gates.jsonl": "5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f",
    "c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean": "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db",
    "c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json": "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
    "c3333-weighted-network-review-v2/reference/actual-weighted-v1-failure-receipt.json": "113815e1f53cf1d13b117bfdf95d81ba2cf6f0eabb4e3a15c474e3900f142258",
    "bridge-observations/47278861761/recovered/research-helper-receipt.json": "d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa",
    "bridge-observations/47278861761/artifact-integrity.json": "512a735f664a3783ac4f84c0be8c7a29a5fb8c11f3ffb955fe578669b836c298",
    "CROSS-FOLD-PREPARATION-V1-SOURCE-REVIEW.json": "3baf9bc08dafd639fcb6b7c95a13b98057f9257dd1756d2f5c8b46a1d7a74e81",
}


def read_only_audit(event, args):
    if event == "open":
        _, mode, flags = args
        assert not (isinstance(mode, str) and any(c in mode for c in "wax+")), event
        assert not (isinstance(flags, int) and flags &
                    (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)), event
    if event in {"os.remove", "os.rename", "os.rmdir", "os.mkdir", "os.chmod", "os.chown",
                 "os.link", "os.symlink", "os.truncate", "os.utime", "os.system"}:
        raise AssertionError("check-only audit rejected " + event)
    if event.startswith(("subprocess.", "socket.", "urllib.", "http.client.")):
        raise AssertionError("check-only audit rejected " + event)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_manifest(directory):
    manifest = json.loads((directory / "MANIFEST.json").read_text())
    expected = {"MANIFEST.json"}
    for row in manifest["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        data = (directory / rel).read_bytes()
        assert len(data) == row["bytes"] and digest(data) == row["sha256"], str(rel)
        expected.add(rel.as_posix())
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
    assert actual == expected, (directory.name, sorted(actual ^ expected))
    return len(actual)


def main():
    sys.addaudithook(read_only_audit)
    checks = []
    raw = {name: (ROOT / name).read_bytes() for name in PINS}
    assert {name: digest(data) for name, data in raw.items()} == PINS
    assert check_manifest(ROOT / "c3333-cross-extension-preparation-v2") == 9
    assert check_manifest(ROOT / "c3333-weighted-network-review-v2") == 23
    checks.append("Exact dependency pins and complete sealed source-packet inventories")

    signed = json.loads(raw["c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json"])
    assert signed["helper_check_passed"] is True
    assert signed["module_count"] == 5 and signed["theorem_count"] == 54
    signed_module = next(m for m in signed["compile_ledger"]["modules"]
                         if m["module"] == "SignedGateAssembly35Review")
    assert signed_module["kernel_compile_success"] is True
    assert signed_module["source_sha256"] == PINS["c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean"]
    checks.append("Genuine signed V2 five-module / 54-report successful dependency receipt")

    failed = json.loads(raw["c3333-weighted-network-review-v2/reference/actual-weighted-v1-failure-receipt.json"])
    assert failed["helper_check_passed"] is False
    assert failed["evidence_commit"] == "f1880e92b3cf549c1e68fd2dd20cb25f9625646b"
    failed_module = failed["compile_ledger"]["modules"][-1]
    assert failed_module["module"] == "WeightedNetwork35Review"
    assert failed_module["source_sha256"] == "1a982713e93bfbea1cc9c3f2bbd619759c762cef4119a81439dffbd8512736bd"
    assert failed_module["compiler_errors"][0]["data"] == "unexpected token 'variable'; expected '_' or identifier"
    assert len(failed_module["compiler_errors"]) == 101
    checks.append("Actual weighted V1 parser/cascade failure retained as false evidence")

    weighted_v2 = json.loads(raw["bridge-observations/47278861761/recovered/research-helper-receipt.json"])
    assert weighted_v2["helper_check_passed"] is False
    assert weighted_v2["observed_axiom_report_count"] == 54
    assert weighted_v2["evidence_commit"] == "59aef16cf812f8cc2c9683643b30ae83f4a2c7fe"
    actual = weighted_v2["compile_ledger"]["modules"][-1]
    assert actual["source_sha256"] == PINS["c3333-weighted-network-review-v2/WeightedNetwork35Review.lean"]
    assert actual["exit_code"] == -9 and actual["stopped_for"] is None
    assert actual["timeout_seconds"] == 300 and actual["compiler_errors"] == []
    assert actual["stdout_sha256"] == actual["stderr_sha256"] == digest(b"")
    before = dict(line.split() for line in actual["cgroup_memory_events_before"].splitlines())
    after = dict(line.split() for line in actual["cgroup_memory_events_after"].splitlines())
    assert [before[k] for k in ["max", "oom", "oom_kill"]] == ["0", "0", "0"]
    assert [after[k] for k in ["max", "oom", "oom_kill"]] == ["7572", "34", "1"]
    integrity = json.loads(raw["bridge-observations/47278861761/artifact-integrity.json"])
    assert integrity["integrity_passed"] is True and integrity["hosted_helper_check_passed"] is False
    assert integrity["raw_receipt_sha256"] == PINS["bridge-observations/47278861761/recovered/research-helper-receipt.json"]
    checks.append("Genuine weighted V2 OOM failure and artifact integrity; no internal boundary inferred")

    source = (HERE / SOURCE).read_bytes()
    assert len(source) == SOURCE_BYTES and digest(source) == SOURCE_SHA
    text = source.decode()
    code = re.sub(r"/-[\s\S]*?-/", "", text)
    assert re.findall(r"^import ([^\n]+)", code, re.M) == IMPORTS
    assert re.findall(r"^theorem (\w+)", code, re.M) == THEOREMS
    assert re.findall(r"^#print axioms (\w+)", code, re.M) == THEOREMS
    assert re.findall(r"^def (\w+)", code, re.M) == DEFINITIONS
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|noncomputable|run_cmd|run_tac|set_option|variable)\b", code)
    assert "#eval" not in code and code.count("decide +kernel") == 1
    assert not re.search(r"\b(Injective|Nodup|Distinct)\b", code)
    assert "#[]" not in code and "⟨#[" not in code
    assert "crossGates.length = 66 ∧ freshSequence 9150 crossGates = true" in code
    assert "extendGates (bound + 2) rest (extendGate bound gate assign)" in code
    assert "sum = (bound + 1, true) ∧ carry = (bound + 2, true)" in code
    checks.append("Exact 13 theorem/report names, seven definitions, two imports and source-policy scan")

    review = json.loads(raw["CROSS-FOLD-PREPARATION-V1-SOURCE-REVIEW.json"])
    assert review["status"] == "NO_CONCRETE_SOURCE_BLOCKER_FOUND_NOT_KERNEL_CHECKED"
    assert review["source"]["sha256"] == SOURCE_SHA and review["source"]["bytes"] == SOURCE_BYTES
    assert review["theorems"] == ["Packing35.CrossFoldReview." + n for n in THEOREMS]
    assert review["imports"] == IMPORTS and review["required_source_changes"] == []
    assert review["kernel_checked"] is False and review["lean_executed"] is False
    checks.append("Independent review of all 13 unchanged source bodies, explicitly not a kernel result")

    selected = [json.loads(line) for line in raw["c3333-weighted-network-review-v2/cross-gates.jsonl"].splitlines()]
    ledger = [json.loads(line) for line in raw["c3333-counter-network-review/gates.jsonl"].splitlines()]
    assert len(selected) == 66 and selected == ledger[:66]
    assert Counter(g["kind"] for g in selected) == {"full": 62, "half": 4}
    weighted = raw["c3333-weighted-network-review-v2/WeightedNetwork35Review.lean"].decode()
    prefix = weighted.split("def crossInput0", 1)[0]
    parsed = []
    for match in re.finditer(r"\.(half|full)\s+((?:\(\d+,\s*(?:true|false)\)\s*){4,5})", prefix):
        literals = [(int(idx), polarity == "true")
                    for idx, polarity in re.findall(r"\((\d+),\s*(true|false)\)", match[2])]
        parsed.append((match[1], literals))
    expected = [(g["kind"], [(abs(x), x > 0) for x in g["inputs"]] +
                 [(g["sum_output"], True), (g["carry_output"], True)]) for g in selected]
    assert parsed == expected
    checks.append("Imported ordered gate definitions exactly match all 66 original ledger entries")

    clause_lines = raw["c3333-weighted-network-review-v2/cross-clause-block.cnf"].decode().splitlines()
    clauses = []
    for line in clause_lines:
        if not line or line.startswith(("c", "p")):
            continue
        values = [int(x) for x in line.split()]
        assert values[-1] == 0
        clauses.append(values[:-1])
    assert len(clauses) == 903
    outputs = []
    clause_count = 0
    for j, gate in enumerate(selected):
        bound = 9150 + 2*j
        assert gate["gate_index"] == j and gate["network_index"] == 0
        assert gate["allocator_before"] == bound and gate["allocator_after"] == bound + 2
        assert [gate["sum_output"], gate["carry_output"]] == [bound + 1, bound + 2]
        assert len(gate["inputs"]) == (3 if gate["kind"] == "full" else 2)
        assert all(0 < abs(lit) <= bound for lit in gate["inputs"])
        lo, hi = gate["base_clause_rows_inclusive"]
        assert lo == 60494 + clause_count
        rows = clauses[lo - 60494:hi - 60494 + 1]
        assert len(rows) == (14 if gate["kind"] == "full" else 7)
        support = {abs(lit) for lit in gate["inputs"]} | {bound + 1, bound + 2}
        assert all(0 < abs(lit) <= bound + 2 and abs(lit) in support
                   for row in rows for lit in row)
        outputs.extend([bound + 1, bound + 2])
        clause_count += len(rows)
    assert clause_count == 896 and outputs == list(range(9151, 9283))
    checks.append("Exact input freshness, 132 contiguous output IDs and support of all 896 saved gate clauses")

    network = json.loads(raw["c3333-weighted-network-review-v2/cross-network.json"])
    assert network["initial_signed_literals"] == list(range(1082, 1151))
    assert network["input_occurrences"] == 69
    assert network["output_bits_low_to_high"] == [9217, 9251, 9267, 9275, 9279, 9281, 9282]
    assert clauses[896:] == network["exact_units"] == [[9217], [9251], [-9267], [-9275], [-9279], [-9281], [-9282]]
    assert network["exact_target"] == 3
    assert network["initial_max_id"] == 9150 and network["final_max_id"] == 9282
    assert Counter(g["input_level"] for g in selected) == {0: 34, 1: 17, 2: 8, 3: 4, 4: 2, 5: 1}
    checks.append("Exact 69 boundary occurrences, six levels, seven outputs and unchanged target-three units")

    provenance = json.loads((HERE / "PROVENANCE.json").read_text())
    assert provenance["source_sha256"] == SOURCE_SHA
    assert provenance["source_bytes"] == SOURCE_BYTES
    assert provenance["theorems"] == ["Packing35.CrossFoldReview." + n for n in THEOREMS]
    assert provenance["imports"] == IMPORTS
    assert provenance["source_independently_reviewed"] is True
    assert provenance["imported_weighted_v2_status"] == "ACTUAL_HOSTED_OOM_FAILURE"
    assert provenance["pinned_sources"] == [{"path": name, "bytes": len(raw[name]), "sha256": pin}
                                             for name, pin in PINS.items()]
    for flag in ["new_modules_kernel_checked", "weighted_source_result_assumed", "official_checked",
                 "full_root_accepted", "publication_ready", "lean_executed", "network_accessed"]:
        assert provenance[flag] is False, flag
    checks.append("Provenance and scope flags remain explicitly uncompiled and unpublished")

    assert {name: digest((ROOT / name).read_bytes()) for name in PINS} == PINS
    assert (HERE / SOURCE).read_bytes() == source
    checks.append("All source and dependency bytes protected through the check-only run")
    sealed = (HERE / "MANIFEST.json").exists()
    if sealed:
        check_manifest(HERE)
        checks.append("Final sealed packet payload sizes, hashes and exact file inventory")

    print(json.dumps({
        "kind": "bounded_cross_fold_static_preparation_audit",
        "passed": True, "checks": checks, "check_count": len(checks),
        "source": SOURCE, "source_bytes": SOURCE_BYTES, "source_sha256": SOURCE_SHA,
        "imports": IMPORTS, "theorem_count": len(THEOREMS),
        "theorems": ["Packing35.CrossFoldReview." + n for n in THEOREMS],
        "gate_count": 66, "gate_clauses": 896, "target_units": 7, "total_clauses": 903,
        "fresh_output_ids": [9151, 9282], "original_id_bound": 9150,
        "input_occurrences": 69, "level_gate_counts": [34, 17, 8, 4, 2, 1],
        "exact_saved_gate_and_clause_data_reused_by_import": True,
        "deterministic_fold_and_every_prefix_invariant_present_as_source": True,
        "generic_signed_repeated_input_semantics_preserved_in_source": True,
        "prior_packets_unchanged": True, "check_only_write_network_subprocess_guard_enabled": True,
        "sealed_manifest_verified": sealed,
        "allocation_certificate_kernel_checked": False,
        "new_modules_kernel_checked": False, "weighted_source_result_assumed": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "lean_executed": False, "network_accessed": False, "solver_used": False,
        "sampled_assignments": False, "state_control_or_target_lease_changed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
