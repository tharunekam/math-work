#!/usr/bin/env python3
"""Reconstruct the single proof-body delta in memory and verify only frozen inputs."""
from pathlib import Path
import difflib
import hashlib
import json
import os
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OLD_PATH = "c3333-weighted-network-review-v2/WeightedNetwork35Review.lean"
OLD_SHA = "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730"
SOURCE = "WeightedNetwork35Review.lean"
SOURCE_SHA = "2a0935acf91684858fbb2c325afa2757e48f5cb6b46ba7703b916281ef6cf1e9"
SOURCE_BYTES = 85098
BODY_SHA = "48fddaf8d09a6a4fb398f2986864e07e8ab75ecd553daf49f70d2e1544f06e06"
THEOREMS = ["cross_level_" + str(i) + "_conservation" for i in range(6)] + [
    "cross_gates_conservation", "cross_formula_eq", "cross_units_iff",
    "cross_units_value", "cross_exact_three"]
PINS = {
    "c3333-weighted-network-review-v2/MANIFEST.json": "534ad23412b23dd96f76262e378d319f5ebdaafa72da524ad41b01319c8cda6b",
    OLD_PATH: OLD_SHA,
    "c3333-weighted-network-review-v2/cross-gates.jsonl": "c5769e337b87690f1f51a5292246afab30b1471190c950618ccbd662fb4ea098",
    "c3333-weighted-network-review-v2/cross-clause-block.cnf": "dc87820bd968b9aa16b1a383e68e5ad6ce463642645404636503915e6be778fc",
    "c3333-weighted-prefix-preparation-v1/MANIFEST.json": "9eae55114b6f3d269b937e2ea585dd84d0d9dfd6a45a964e2a8a15372cba108f",
    "bridge-observations/47282660429/recovered/research-helper-receipt.json": "8919536693dea356ef3fa91813c0ff5f707b0515dbc7ba4f5bf88e67f1ebc858",
    "bridge-observations/47282660429/artifact-integrity.json": "d73549115aca2cd72183faf7b7134c8368671d033c17e69f9b6338406d288b8f",
    "bridge-observations/47278861761/recovered/research-helper-receipt.json": "d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa",
    "c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json": "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
    "c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean": "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db",
    "c3333-counter-gates-review-v2/reference/Init-Data-Array-Lemmas.lean": "d3d343ae6aec3ee4de41c7008e4391a923befa309428a5aea8681e6c47f32721",
    "c3333-signed-gate-assembly-review-v2/reference/Std-Sat-CNF-Basic.lean": "3a7adef51325558e2529fdab9cacf6ddd2aa991ca501e8e945d9bd6eaeec4228",
    "WEIGHTED-NETWORK-V3-SOURCE-REVIEW.json": "e2ba9d7040e837b37f8ff2a955c335bc80e475bc35cb0921a8a56a5e59a5d15c",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def reconstruct(old, body):
    assert len(old) == 84239 and digest(old) == OLD_SHA
    assert len(body) == 1102 and digest(body) == BODY_SHA
    start = old.index(b"theorem cross_formula_eq :")
    body_start = old.index(b":= by\n", start) + len(b":= by\n")
    stop = old.index(b"theorem cross_units_iff", body_start)
    result = old[:body_start] + body + old[stop:]
    assert result[:body_start] == old[:body_start]
    assert result[body_start + len(body):] == old[stop:]
    return result, body_start, stop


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


def main():
    sys.addaudithook(read_only_audit)
    checks = []
    raw = {name: (ROOT / name).read_bytes() for name in PINS}
    assert {name: digest(data) for name, data in raw.items()} == PINS
    check_manifest(ROOT / "c3333-weighted-network-review-v2")
    check_manifest(ROOT / "c3333-weighted-prefix-preparation-v1")
    checks.append("Exact prior full and diagnostic source packets remain sealed and unchanged")

    old = raw[OLD_PATH]
    body = (HERE / "PROOF_BODY.txt").read_bytes()
    generated, body_start, stop = reconstruct(old, body)
    source = (HERE / SOURCE).read_bytes()
    assert source == generated and len(source) == SOURCE_BYTES and digest(source) == SOURCE_SHA
    expected_diff = "".join(difflib.unified_diff(
        old.decode().splitlines(keepends=True), source.decode().splitlines(keepends=True),
        fromfile="WeightedNetwork35Review.v2.lean", tofile="WeightedNetwork35Review.v3.lean"))
    assert (HERE / "source.diff").read_text() == expected_diff
    assert stop - body_start == 243
    checks.append("Exact one-body replacement reconstructed; every outside byte preserved")

    text = source.decode()
    old_text = old.decode()
    code = re.sub(r"/-[\s\S]*?-/", "", text)
    assert re.findall(r"^theorem (\w+)", text, re.M) == THEOREMS
    assert re.findall(r"^#print axioms (\w+)", text, re.M) == THEOREMS
    assert re.findall(r"^(?:def|theorem) (\w+)", text, re.M) == re.findall(r"^(?:def|theorem) (\w+)", old_text, re.M)
    assert re.findall(r"^import ([^\n]+)", code, re.M) == ["SignedGateAssembly35Review"]
    old_headers = re.findall(r"^theorem [\s\S]*?:= by\n", old_text, re.M)
    new_headers = re.findall(r"^theorem [\s\S]*?:= by\n", text, re.M)
    assert len(old_headers) == 11 and old_headers == new_headers
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_tac|set_option|variable)\b", code)
    assert "decide +kernel" not in code and "decide" not in body.decode()
    assert "exact Array.toList_append" in body.decode()
    assert "gates.foldr (fun gate rows => gate.formula.clauses.toList ++ rows) []" in body.decode()
    assert "rw [append_rows, assemble_rows]" in body.decode()
    assert "substituteCNF, Array.toList_map] <;> rfl" in body.decode()
    checks.append("All 11 statements/reports and public declarations retained; only local list reconstruction added")

    gates_text = text[text.index("def crossLevel0"):text.index("def crossInput0")]
    formula_text = text[text.index("def crossFormula"):text.index("theorem cross_formula_eq")]
    assert len(re.findall(r"^\s+\.(?:half|full)\b", gates_text, re.M)) == 66
    assert len(re.findall(r"^\s+\[", formula_text, re.M)) == 903
    assert gates_text == old_text[old_text.index("def crossLevel0"):old_text.index("def crossInput0")]
    assert formula_text == old_text[old_text.index("def crossFormula"):old_text.index("theorem cross_formula_eq")]
    assert source[:30194] == old[:30194]
    checks.append("Exact 66 gates and 903 ordered literal clauses unchanged; accepted B prefix body unchanged")

    receipt = json.loads(raw["bridge-observations/47282660429/recovered/research-helper-receipt.json"])
    assert receipt["helper_check_passed"] is False and receipt["observed_axiom_report_count"] == 62
    assert receipt["module_count"] == 8 and receipt["theorem_count"] == 70
    assert receipt["evidence_commit"] == "197ebe635f698d036ed585f5a290cb0df6af26c0"
    modules = receipt["compile_ledger"]["modules"]
    assert len(modules) == 8 and all(m["kernel_compile_success"] for m in modules[:7])
    expected_modules = [
        ("WeightedNetwork35ReviewPrefixA", "2d28bc91703f823313f70b7e91cce0584e4e9b57f188373ba140b08d052ad954", 1),
        ("WeightedNetwork35ReviewPrefixB", "0854c7809738d320c74c5101fe681548640a083c06f62ffafde2e4adfb75206e", 7),
        ("WeightedNetwork35ReviewPrefixC", "df5678a1a3067d2a3ff6d12c53ed4dd90c6b3ba406e2caa6e29601a41a146416", 8),
    ]
    for entry, (name, pin, _) in zip(modules[-3:], expected_modules, strict=True):
        assert entry["module"] == name and entry["source_sha256"] == pin
        assert entry["timeout_seconds"] == 180 and entry["compiler_errors"] == []
    for tag, count in [("A", 1), ("B", 7)]:
        names = [name for name in receipt["axioms"] if name.startswith("Packing35.WeightedPrefix" + tag + "Review.")]
        assert set(names) == {"Packing35.WeightedPrefix" + tag + "Review." + name for name in THEOREMS[:count]}
        assert all(set(receipt["axioms"][name]) <= {"propext", "Classical.choice", "Quot.sound"} for name in names)
    assert not any(name.startswith("Packing35.WeightedPrefixCReview.") for name in receipt["axioms"])
    failed = modules[-1]
    assert failed["kernel_compile_success"] is False and failed["exit_code"] == -15
    assert failed["stopped_for"] == "module_timeout"
    assert failed["stdout_sha256"] == failed["stderr_sha256"] == digest(b"")
    before = dict(line.split() for line in failed["cgroup_memory_events_before"].splitlines())
    after = dict(line.split() for line in failed["cgroup_memory_events_after"].splitlines())
    assert [before[k] for k in ["max", "oom", "oom_kill"]] == ["0", "0", "0"]
    assert [after[k] for k in ["max", "oom", "oom_kill"]] == ["5214", "0", "0"]
    integrity = json.loads(raw["bridge-observations/47282660429/artifact-integrity.json"])
    assert integrity["integrity_passed"] is True and integrity["hosted_helper_check_passed"] is False
    assert integrity["axiom_report_count"] == 62
    assert integrity["raw_receipt_sha256"] == PINS["bridge-observations/47282660429/recovered/research-helper-receipt.json"]
    checks.append("Genuine A/B kernel success and C timeout, 62 reports, exact artifact integrity and no inferred command boundary")

    signed = json.loads(raw["c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json"])
    assert signed["helper_check_passed"] is True and signed["module_count"] == 5 and signed["theorem_count"] == 54
    weighted_v2 = json.loads(raw["bridge-observations/47278861761/recovered/research-helper-receipt.json"])
    assert weighted_v2["helper_check_passed"] is False and weighted_v2["observed_axiom_report_count"] == 54
    actual_weighted = weighted_v2["compile_ledger"]["modules"][-1]
    assert actual_weighted["source_sha256"] == OLD_SHA and actual_weighted["exit_code"] == -9
    assert "oom_kill 1\n" in actual_weighted["cgroup_memory_events_after"]
    checks.append("Accepted signed dependency set retained; earlier full V2 OOM remains separate false evidence")

    array_api = raw["c3333-counter-gates-review-v2/reference/Init-Data-Array-Lemmas.lean"].decode()
    cnf_api = raw["c3333-signed-gate-assembly-review-v2/reference/Std-Sat-CNF-Basic.lean"].decode()
    assert "theorem toList_map {f : α → β} {xs : Array α} : (xs.map f).toList = xs.toList.map f" in array_api
    assert "toList_append" in array_api and "List.foldr_cons" in array_api
    assert "def append (f1 f2 : CNF α) : CNF α :=\n  { clauses := f1.clauses ++ f2.clauses }" in cnf_api
    checks.append("Pinned cached CNF append and Array row-list interfaces support the local proof construction")

    review = json.loads(raw["WEIGHTED-NETWORK-V3-SOURCE-REVIEW.json"])
    assert review["result"].startswith("PASS:") and review["required_source_changes"] == []
    assert review["reviewed_source"]["sha256"] == SOURCE_SHA and review["reviewed_source"]["bytes"] == SOURCE_BYTES
    assert review["reviewed_diff"]["sha256"] == digest((HERE / "source.diff").read_bytes())
    assert review["change_scope"]["declaration_and_report_inventory"] == THEOREMS
    assert review["kernel_compile_success"] is False and review["helper_check_passed"] is False
    checks.append("Focused independent review of the exact one-body delta, explicitly not kernel or runtime acceptance")

    provenance = json.loads((HERE / "PROVENANCE.json").read_text())
    assert provenance["source_sha256"] == SOURCE_SHA and provenance["source_bytes"] == SOURCE_BYTES
    assert provenance["old_source_sha256"] == OLD_SHA
    assert provenance["source_independently_reviewed"] is True
    assert provenance["theorems"] == ["Packing35.WeightedNetworkReview." + n for n in THEOREMS]
    assert provenance["required_modules"] == 6 and provenance["required_reports"] == 65
    assert provenance["required_weighted_reports"] == 11
    assert provenance["requested_weighted_timeout_seconds"] == 300
    assert provenance["requested_global_compile_seconds"] == 1320
    assert provenance["requested_global_audit_seconds"] == 180 and provenance["requested_memory_limit"] == "6g"
    assert provenance["pinned_sources"] == [{"path": name, "bytes": len(raw[name]), "sha256": pin}
                                             for name, pin in PINS.items()]
    for flag in ["internal_failed_command_identified", "resource_improvement_measured", "new_modules_kernel_checked",
                 "official_checked", "full_root_accepted", "publication_ready", "lean_executed",
                 "network_accessed", "state_control_or_target_lease_changed"]:
        assert provenance[flag] is False, flag
    checks.append("Original full 11/65 acceptance and resource bounds unchanged; revision remains uncompiled")

    assert {name: digest((ROOT / name).read_bytes()) for name in PINS} == PINS
    assert (HERE / SOURCE).read_bytes() == source and (HERE / "PROOF_BODY.txt").read_bytes() == body
    checks.append("All source/dependency bytes protected during guarded check-only execution")
    sealed = (HERE / "MANIFEST.json").exists()
    if sealed:
        check_manifest(HERE)
        checks.append("Final sealed packet exact inventory, bytes and hashes")
    print(json.dumps({
        "kind": "weighted_v3_single_proof_reconstruction_static_review",
        "passed": True, "checks": checks, "check_count": len(checks),
        "source": SOURCE, "source_bytes": SOURCE_BYTES, "source_sha256": SOURCE_SHA,
        "old_source_sha256": OLD_SHA, "changed_body": "cross_formula_eq",
        "old_body_bytes": 243, "new_body_bytes": len(body), "public_helper_count_added": 0,
        "all_11_statements_and_reports_preserved": True, "other_ten_proof_bodies_byte_identical": True,
        "all_public_definitions_and_66_gates_903_clauses_byte_identical": True,
        "basis_prefix_run": 47282660429, "basis_prefix_successes": ["A", "B"],
        "basis_prefix_failure": "C: module_timeout; zero recorded OOM kills",
        "required_modules": 6, "required_reports": 65, "required_weighted_reports": 11,
        "sealed_manifest_verified": sealed, "prior_frozen_packets_unchanged": True,
        "internal_failed_command_identified": False, "resource_improvement_measured": False,
        "new_modules_kernel_checked": False, "official_checked": False,
        "full_root_accepted": False, "publication_ready": False,
        "lean_executed": False, "network_accessed": False,
        "state_control_or_target_lease_changed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
