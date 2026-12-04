#!/usr/bin/env python3
"""Read-only deterministic check of the concrete cross-network source packet."""
import sys
sys.dont_write_bytecode = True

import argparse
import importlib.util
import json
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE_SHA = "1a982713e93bfbea1cc9c3f2bbd619759c762cef4119a81439dffbd8512736bd"
GENERATOR_SHA = "fac4177e3e971c2d1d6a9242ad3122c252668891bf8450dac814dae8cf479847"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", required=True)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    blocked_events = []

    def readonly(event, values):
        blocked = event in {"subprocess.Popen", "os.system", "os.posix_spawn", "socket.connect",
                            "socket.connect_ex", "os.remove", "os.rename", "os.mkdir", "os.rmdir"}
        if event == "open":
            mode = values[1]
            flags = values[2]
            blocked = blocked or (isinstance(mode, str) and any(c in mode for c in "wax+"))
            blocked = blocked or (isinstance(flags, int) and bool(flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)))
        if blocked:
            blocked_events.append(event)
            raise RuntimeError("Read-only checker blocked side effect: " + event)

    sys.addaudithook(readonly)
    spec = importlib.util.spec_from_file_location("cross_network_preparation", HERE / "prepare_cross_network.py")
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    assert generator.digest((HERE / "prepare_cross_network.py").read_bytes()) == GENERATOR_SHA
    before = {name: generator.digest((generator.WORKSPACE / name).read_bytes()) for name in generator.PINS}
    assert before == generator.PINS
    expected, provenance = generator.prepared_files()
    for name, data in expected.items():
        path = HERE / name
        assert path.is_file() and not path.is_symlink()
        assert path.read_bytes() == data, name
    groups = ["pinned_input_hashes_and_generator_identity", "deterministic_generated_files_byte_exact",
              "actual_base_prefix_clause_slice_and_all_gate_schemas", "exact_occurrence_frontiers_and_six_symbolic_identities",
              "genuine_signed_v2_dependency_receipt_and_source_binding"]

    source = (HERE / "WeightedNetwork35Review.lean").read_bytes()
    assert len(source) == 84249 and generator.digest(source) == SOURCE_SHA
    text = source.decode()
    assert re.findall(r"^theorem (\w+)", text, re.M) == generator.THEOREMS
    assert re.findall(r"^#print axioms (\w+)", text, re.M) == generator.THEOREMS
    assert len(generator.THEOREMS) == 11
    assert re.findall(r"^import ([^\n]+)", text, re.M) == ["SignedGateAssembly35Review"]
    assert text.count("namespace Packing35.WeightedNetworkReview") == 1
    assert text.count("end Packing35.WeightedNetworkReview") == 1
    code = re.sub(r"/-[\s\S]*?-/", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_tac|set_option)\b", code)
    assert code.count("decide +kernel") == 1
    assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}", text)
    groups += ["exact_reviewed_source_and_eleven_report_inventory", "module_namespace_import_and_source_policy"]

    def parse_literal_rows(block):
        rows = []
        for line in block.splitlines():
            if re.fullmatch(r"\s*\[.*\],?", line):
                pairs = re.findall(r"\((\d+), (true|false)\)", line)
                assert pairs
                rows.append([int(n) * (1 if sign == "true" else -1) for n, sign in pairs])
        return rows

    cnf_lines = (HERE / "cross-clause-block.cnf").read_text().splitlines()
    assert cnf_lines[0] == "p cnf 9282 903"
    cnf_rows = [list(map(int, line.split())) for line in cnf_lines[1:]]
    assert len(cnf_rows) == 903 and all(row[-1] == 0 for row in cnf_rows)
    cnf_rows = [row[:-1] for row in cnf_rows]
    formula_block = text.split("def crossFormula : CNF ℕ :=", 1)[1].split("theorem cross_formula_eq", 1)[0]
    units_block = text.split("def crossUnits : CNF ℕ :=", 1)[1].split("def crossFormula", 1)[0]
    assert parse_literal_rows(formula_block) == cnf_rows
    assert parse_literal_rows(units_block) == cnf_rows[-7:]
    gates = [json.loads(line) for line in (HERE / "cross-gates.jsonl").read_text().splitlines()]
    assert len(gates) == 66
    for level in range(6):
        block = text.split(f"def crossLevel{level} : List (Gate ℕ) := [", 1)[1].split("\n]", 1)[0]
        parsed = []
        for line in block.splitlines():
            match = re.match(r"\s*\.(half|full) (.*)", line)
            if match:
                pairs = re.findall(r"\((\d+), (true|false)\)", match[2])
                parsed.append((match[1], [int(n) * (1 if sign == "true" else -1) for n, sign in pairs]))
        ledger = [(g["kind"], g["inputs"] + [g["sum_output"], g["carry_output"]]) for g in gates if g["input_level"] == level]
        assert parsed == ledger
    groups.append("independent_parse_of_all_literal_lean_gates_and_903_clauses")

    review = json.loads((HERE / "SOURCE_REVIEW.json").read_text())
    assert review["source_sha256"] == SOURCE_SHA and review["source_bytes"] == len(source)
    assert review["theorem_bodies_reviewed"] == 11
    assert review["review_result"] == "PASS_NO_CONCRETE_SOURCE_BLOCKER"
    assert review["reviewer_executed_lean"] is False
    for key in ("new_modules_kernel_checked", "official_checked", "full_root_accepted", "publication_ready"):
        assert review[key] is False and provenance[key] is False
    groups.append("accurate_source_review_scope_and_no_new_execution_claim")

    expected_names = set(expected) | {"prepare_cross_network.py", "verify_static.py", "README.md", "SOURCE_REVIEW.json"}
    actual_names = {str(path.relative_to(HERE)) for path in HERE.rglob("*") if path.is_file()}
    assert actual_names - {"STATIC_REVIEW.json", "MANIFEST.json"} == expected_names
    assert all(not (HERE / name).is_symlink() for name in actual_names)
    groups.append("exact_packet_file_inventory")
    after = {name: generator.digest((generator.WORKSPACE / name).read_bytes()) for name in generator.PINS}
    assert before == after and not blocked_events
    groups.append("pinned_sources_unchanged_and_no_side_effects")

    if args.check_manifest:
        manifest = json.loads((HERE / "MANIFEST.json").read_text())
        listed = set()
        for row in manifest["files"]:
            name = row["path"]
            assert name not in listed
            rel = Path(name)
            assert not rel.is_absolute() and ".." not in rel.parts
            listed.add(name)
            data = (HERE / name).read_bytes()
            assert len(data) == row["bytes"] and generator.digest(data) == row["sha256"]
        assert listed | {"MANIFEST.json"} == actual_names
        assert manifest["source_sha256"] == SOURCE_SHA
        assert manifest["new_modules_kernel_checked"] is False
        groups.append("sealed_manifest_every_file_size_hash_and_inventory")

    report = {"kind": "focused_read_only_cross_network_preparation_check", "passed": True,
              "groups": groups, "group_count": len(groups), "source_sha256": SOURCE_SHA,
              "source_bytes": len(source), "generator_sha256": GENERATOR_SHA,
              "theorem_reports": 11, "gates": 66, "clauses": 903, "boundary_occurrences": 69,
              "manifest_checked": args.check_manifest, "input_files_unchanged": True,
              "blocked_side_effect_attempts": blocked_events, "lean_executed": False,
              "network_accessed": False, "solver_used": False, "sampled_assignments": False,
              "new_modules_kernel_checked": False, "official_checked": False,
              "full_root_accepted": False, "publication_ready": False}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
