#!/usr/bin/env python3
"""Reconstruct three namespace-separated exact prefixes in memory; check-only CLI."""
from pathlib import Path
import hashlib
import json
import os
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FULL_PATH = "c3333-weighted-network-review-v2/WeightedNetwork35Review.lean"
FULL_SHA = "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730"
ORIGINAL_NAMESPACE = "Packing35.WeightedNetworkReview"
LEVELS = ["cross_level_" + str(i) + "_conservation" for i in range(6)]
FULL_THEOREMS = LEVELS + ["cross_gates_conservation", "cross_formula_eq",
                          "cross_units_iff", "cross_units_value", "cross_exact_three"]
CUTS = [
    {"tag": "A", "module": "WeightedNetwork35ReviewPrefixA",
     "namespace": "Packing35.WeightedPrefixAReview",
     "marker": "theorem cross_level_1_conservation",
     "through": "cross_level_0_conservation", "theorems": LEVELS[:1],
     "full_prefix_bytes": 19955, "full_prefix_lines": 353},
    {"tag": "B", "module": "WeightedNetwork35ReviewPrefixB",
     "namespace": "Packing35.WeightedPrefixBReview",
     "marker": "/-- Exact one-based base-CNF rows 61390 through 61396, target 3. -/",
     "through": "cross_gates_conservation", "theorems": LEVELS + ["cross_gates_conservation"],
     "full_prefix_bytes": 30194, "full_prefix_lines": 474},
    {"tag": "C", "module": "WeightedNetwork35ReviewPrefixC",
     "namespace": "Packing35.WeightedPrefixCReview",
     "marker": "theorem cross_units_iff",
     "through": "cross_formula_eq", "theorems": LEVELS + ["cross_gates_conservation", "cross_formula_eq"],
     "full_prefix_bytes": 82481, "full_prefix_lines": 1402},
]
PINS = {
    "c3333-weighted-network-review-v2/MANIFEST.json": "534ad23412b23dd96f76262e378d319f5ebdaafa72da524ad41b01319c8cda6b",
    FULL_PATH: FULL_SHA,
    "bridge-observations/47278861761/recovered/research-helper-receipt.json": "d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa",
    "bridge-observations/47278861761/artifact-integrity.json": "512a735f664a3783ac4f84c0be8c7a29a5fb8c11f3ffb955fe578669b836c298",
    "c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean": "476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db",
    "c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json": "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8",
    "WEIGHTED-PREFIX-PREPARATION-V1-SOURCE-REVIEW.json": "38b74574637c239b11fe2643380ebfb6a8efff866bd60ca54d5c2a60f24292fe",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def render(full):
    assert len(full) == 84239 and digest(full) == FULL_SHA
    result = []
    for cut in CUTS:
        offset = full.index(cut["marker"].encode())
        assert offset == cut["full_prefix_bytes"]
        original_prefix = full[:offset]
        assert original_prefix.count(b"\n") == cut["full_prefix_lines"]
        old_open = ("namespace " + ORIGINAL_NAMESPACE + "\n").encode()
        new_open = ("namespace " + cut["namespace"] + "\n").encode()
        assert original_prefix.count(old_open) == 1
        assert original_prefix.count(ORIGINAL_NAMESPACE.encode()) == 1
        renamed_prefix = original_prefix.replace(old_open, new_open, 1)
        assert renamed_prefix.replace(new_open, old_open, 1) == original_prefix
        suffix = ("\n" + "\n".join("#print axioms " + n for n in cut["theorems"]) +
                  "\n\nend " + cut["namespace"] + "\n").encode()
        source = renamed_prefix + suffix
        result.append((cut, source, {
            "tag": cut["tag"], "module": cut["module"], "file": cut["module"] + ".lean",
            "namespace": cut["namespace"], "through": cut["through"],
            "source_bytes": len(source), "source_sha256": digest(source),
            "full_prefix_bytes": offset, "full_prefix_lines": cut["full_prefix_lines"],
            "original_prefix_sha256": digest(original_prefix),
            "renamed_prefix_bytes": len(renamed_prefix),
            "renamed_prefix_sha256": digest(renamed_prefix),
            "appended_suffix_bytes": len(suffix), "appended_suffix_sha256": digest(suffix),
            "original_namespace": ORIGINAL_NAMESPACE,
            "opening_namespace_substitutions": 1, "self_qualified_local_substitutions": 0,
            "body_and_table_bytes_otherwise_unchanged": True,
            "namespace_closed": True, "imports": ["SignedGateAssembly35Review"],
            "theorem_count": len(cut["theorems"]),
            "theorems": [cut["namespace"] + "." + n for n in cut["theorems"]],
            "requested_per_prefix_timeout_seconds": 180,
        }))
    return result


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


def main():
    sys.addaudithook(read_only_audit)
    checks = []
    raw = {name: (ROOT / name).read_bytes() for name in PINS}
    assert {name: digest(data) for name, data in raw.items()} == PINS
    check_manifest(ROOT / "c3333-weighted-network-review-v2")
    checks.append("Exact original full source and sealed packet preserved")
    assert re.findall(r"^theorem (\w+)", raw[FULL_PATH].decode(), re.M) == FULL_THEOREMS

    receipt = json.loads(raw["bridge-observations/47278861761/recovered/research-helper-receipt.json"])
    assert receipt["helper_check_passed"] is False and receipt["observed_axiom_report_count"] == 54
    assert receipt["module_count"] == 6 and receipt["theorem_count"] == 65
    assert receipt["evidence_commit"] == "59aef16cf812f8cc2c9683643b30ae83f4a2c7fe"
    modules = receipt["compile_ledger"]["modules"]
    assert len(modules) == 6 and all(m["kernel_compile_success"] for m in modules[:5])
    failed = modules[-1]
    assert failed["module"] == "WeightedNetwork35Review" and failed["source_sha256"] == FULL_SHA
    assert failed["kernel_compile_success"] is False and failed["exit_code"] == -9
    assert failed["timeout_seconds"] == 300 and failed["stopped_for"] is None
    assert failed["compiler_errors"] == []
    assert failed["stdout_sha256"] == failed["stderr_sha256"] == digest(b"")
    before = dict(line.split() for line in failed["cgroup_memory_events_before"].splitlines())
    after = dict(line.split() for line in failed["cgroup_memory_events_after"].splitlines())
    assert [before[k] for k in ["max", "oom", "oom_kill"]] == ["0", "0", "0"]
    assert [after[k] for k in ["max", "oom", "oom_kill"]] == ["7572", "34", "1"]
    integrity = json.loads(raw["bridge-observations/47278861761/artifact-integrity.json"])
    assert integrity["integrity_passed"] is True and integrity["hosted_helper_check_passed"] is False
    assert integrity["run_id"] == 47278861761 and integrity["axiom_report_count"] == 54
    assert integrity["raw_receipt_sha256"] == PINS["bridge-observations/47278861761/recovered/research-helper-receipt.json"]
    assert integrity["zip_sha256"] == "bfd5f9895d3d450c05551d2c078b381228114cd289d662837274e56d8ce702ca"
    checks.append("Genuine weighted V2 OOM failure and artifact integrity; no internal boundary inferred")

    signed = json.loads(raw["c3333-weighted-network-review-v2/reference/actual-signed-v2-receipt.json"])
    assert signed["helper_check_passed"] is True and signed["module_count"] == 5 and signed["theorem_count"] == 54
    checks.append("Genuine signed five-module / 54-report accepted dependency set")

    rows = []
    all_prefix_names = []
    current_sources = {}
    for cut, source, row in render(raw[FULL_PATH]):
        path = HERE / row["file"]
        assert path.read_bytes() == source
        current_sources[row["file"]] = source
        text = source.decode()
        code = re.sub(r"/-[\s\S]*?-/", "", text)
        assert re.findall(r"^import ([^\n]+)", code, re.M) == ["SignedGateAssembly35Review"]
        assert re.findall(r"^namespace ([^\n]+)", code, re.M) == [cut["namespace"]]
        assert re.findall(r"^end ([^\n]+)", code, re.M) == [cut["namespace"]]
        assert re.findall(r"^theorem (\w+)", code, re.M) == cut["theorems"]
        assert re.findall(r"^#print axioms (\w+)", code, re.M) == cut["theorems"]
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_tac|set_option|variable)\b", code)
        assert ORIGINAL_NAMESPACE not in code
        assert code.count("decide +kernel") == (1 if cut["tag"] == "C" else 0)
        rows.append(row)
        all_prefix_names.extend(row["theorems"])
    assert len(all_prefix_names) == len(set(all_prefix_names)) == 16
    assert len(signed["axioms"]) == 54
    assert len(set(signed["axioms"]) | set(all_prefix_names)) == 70
    assert [row["theorem_count"] for row in rows] == [1, 7, 8]
    checks.append("All three exact byte-prefix reconstructions with only one declared namespace substitution")
    checks.append("Distinct closed namespaces, 16 unique new audit names, sole unchanged import and no proof-body edits")

    review = json.loads(raw["WEIGHTED-PREFIX-PREPARATION-V1-SOURCE-REVIEW.json"])
    assert review["status"] == "INDEPENDENT_EXACT_PREFIX_SOURCE_SHAPE_REVIEW_PASS_UNCOMPILED"
    assert review["basis_source"]["sha256"] == FULL_SHA
    assert review["diagnostic_reports"] == 70 and review["full_weighted_reports_still_required"] == 11
    assert review["new_modules_kernel_checked"] is False and review["lean_executed"] is False
    for reviewed, row in zip(review["prefixes"], rows, strict=True):
        assert reviewed["module"] == row["module"] and reviewed["namespace"] == row["namespace"]
        assert reviewed["sha256"] == row["source_sha256"] and reviewed["bytes"] == row["source_bytes"]
        assert reviewed["theorems"] == row["theorems"]
    prior_provenance = (HERE / "reference/PRE_REVIEW_PROVENANCE.json").read_bytes()
    assert len(prior_provenance) == review["construction_provenance"]["bytes"]
    assert digest(prior_provenance) == review["construction_provenance"]["sha256"]
    assert json.loads(prior_provenance)["prefixes"] == rows
    checks.append("Independent exact-prefix review bound with its unchanged pre-review construction snapshot")

    provenance = json.loads((HERE / "PROVENANCE.json").read_text())
    assert provenance["prefixes"] == rows
    assert provenance["independent_namespace_cut_review_completed"] is True
    assert provenance["full_weighted_source_sha256"] == FULL_SHA
    assert provenance["full_weighted_required_theorems"] == [ORIGINAL_NAMESPACE + "." + n for n in FULL_THEOREMS]
    assert provenance["diagnostic_module_count"] == 8 and provenance["diagnostic_report_count"] == 70
    assert provenance["full_acceptance_module_count"] == 6 and provenance["full_acceptance_report_count"] == 65
    assert provenance["diagnostic_new_report_counts"] == [1, 7, 8]
    assert provenance["requested_per_prefix_timeout_seconds"] == 180
    assert provenance["requested_global_compile_seconds"] == 1320
    assert provenance["requested_global_audit_seconds"] == 180
    assert provenance["requested_memory_limit"] == "6g"
    for key in ["prefix_results_replace_full_acceptance", "internal_oom_boundary_inferred",
                "new_modules_kernel_checked", "official_checked", "full_root_accepted", "publication_ready",
                "lean_executed", "network_accessed", "state_control_or_target_lease_changed"]:
        assert provenance[key] is False, key
    assert provenance["pinned_sources"] == [{"path": name, "bytes": len(raw[name]), "sha256": pin}
                                             for name, pin in PINS.items()]
    checks.append("Full 11/65 acceptance retained independently; all 70 diagnostic names and unchanged runtime requests bound")

    assert {name: digest((ROOT / name).read_bytes()) for name in PINS} == PINS
    assert all((HERE / name).read_bytes() == data for name, data in current_sources.items())
    checks.append("Check-only source/dependency protection with file-write, subprocess and network guards")
    sealed = (HERE / "MANIFEST.json").exists()
    if sealed:
        check_manifest(HERE)
        checks.append("Final sealed packet exact inventory, payload sizes and hashes")

    print(json.dumps({
        "kind": "weighted_v2_exact_prefix_diagnostic_static_audit",
        "passed": True, "checks": checks, "check_count": len(checks),
        "basis_run": 47278861761, "basis_source_sha256": FULL_SHA,
        "prefixes": rows, "all_prefix_report_names_unique": True,
        "diagnostic_module_count": 8, "diagnostic_report_count": 70,
        "full_acceptance_module_count": 6, "full_acceptance_report_count": 65,
        "full_weighted_required_report_count": 11,
        "prefix_results_replace_full_acceptance": False,
        "internal_oom_boundary_inferred": False,
        "sealed_manifest_verified": sealed, "prior_frozen_packets_unchanged": True,
        "new_modules_kernel_checked": False, "official_checked": False,
        "full_root_accepted": False, "publication_ready": False,
        "lean_executed": False, "network_accessed": False,
        "state_control_or_target_lease_changed": False,
    }, indent=2))


if __name__ == "__main__":
    main()
