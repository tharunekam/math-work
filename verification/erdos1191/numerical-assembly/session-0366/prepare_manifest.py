#!/usr/bin/env python3
"""Bind the reviewed numerical-assembly candidates to immutable source copies."""

import hashlib
import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
REL = Path("verification/erdos1191/numerical-assembly/session-0366")
BASE = "f1741d46df71efeb21c63c00227de8857a11f7b3"
OWN_NAMES = {
    "AnnularStatistics0366": ["annulus_card_le", "proxy_square_le", "annular_proxy_second_moment_le", "aligned_low_mass",
                              "aligned_low_second_moment_le", "aligned_minimum_proxy_square_le", "aligned_remote_population_le"],
    "AnnularNumericalTest0366": ["aligned_error_bound", "scalar_test"],
    "AnnularHorizonAssembly0366": ["actual_annular_horizons"],
    "ExpectedTypes": ["annulus_card_le", "proxy_square_le", "annular_proxy_second_moment_le", "aligned_low_mass",
                      "aligned_low_second_moment_le", "aligned_minimum_proxy_square_le", "aligned_remote_population_le",
                      "aligned_error_bound", "scalar_test", "actual_annular_horizons"],
}
OWN_IMPORTS = {
    "AnnularStatistics0366": ["import Mathlib", "import LowAnnularProxyMass0366", "import lemmas.RemoteAnnularPartitionL8f5"],
    "AnnularNumericalTest0366": ["import Mathlib", "import lemmas.LocalHorizonAllowanceC022", "import lemmas.WeightedSumsetLowerC022"],
    "AnnularHorizonAssembly0366": ["import AnnularStatistics0366", "import AnnularNumericalTest0366",
                                   "import lemmas.RemoteAnnularSecondMomentL8f5", "import lemmas.LocalHorizonCriterionC022"],
    "ExpectedTypes": ["import AnnularHorizonAssembly0366"],
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    root = Path.cwd()
    target = root / REL
    spec = importlib.util.spec_from_file_location("numerical_inventory", target / "source_inventory.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    provenance = json.loads((target / "dependency-provenance.json").read_bytes())
    need(provenance["baseline_commit"] == BASE, "frozen baseline")
    sources = list(provenance["sources"])
    for row in sources:
        data = (root / row["candidate_path"]).read_bytes()
        need(len(data) == row["candidate_bytes"] and sha(data) == row["candidate_sha256"] and
             parser.inventory(data.decode()) == row["inventory"], "frozen dependency changed: " + row["module"])
    for name, short_names in OWN_NAMES.items():
        path = REL / "ExpectedTypes.lean" if name == "ExpectedTypes" else Path("lemmas") / (name + ".lean")
        data = (root / path).read_bytes()
        actual = parser.inventory(data.decode())
        namespace = "NumericalAssemblyExpected0366" if name == "ExpectedTypes" else name
        need([row["name"] for row in actual["public_declarations"]] ==
             [namespace + "." + short for short in short_names], "owned public API: " + name)
        need(actual["imports"] == OWN_IMPORTS[name] and actual["original_prints"] == [], "owned import/source commands")
        dependencies = [line.split()[-1] for line in actual["imports"] if
                        line.split()[-1].split(".")[0] not in {"Mathlib", "Init", "Std", "Lean", "Lake"}]
        need(set(dependencies) <= {row["module"] for row in sources}, "missing or out-of-order new dependency")
        sources.append({
            "module": name, "candidate_path": str(path), "stage_path": name + ".lean",
            "candidate_bytes": len(data), "candidate_sha256": sha(data),
            "origin": "independent_contracts" if name == "ExpectedTypes" else "new_component",
            "internal_imports": dependencies, "native_module_companions_expected": data.startswith(b"module\n"),
            "inventory": actual,
        })
    need(len(sources) == 35, "complete module closure")
    public_count = sum(len(row["inventory"]["public_declarations"]) for row in sources)
    print_count = sum(len(row["inventory"]["original_prints"]) for row in sources)
    need(public_count == 265 and print_count == 84, "complete public and original-print inventory")
    # Runtime pins are copied from the already reviewed toolchain receipt only.
    previous = json.loads((root / "verification/erdos1191/low-annular/session-0366/source-bindings.json").read_bytes())
    runtime_keys = ["formal_conjectures_commit", "mathlib_commit", "lean_version", "lean_commit", "lean_archive_sha256",
                    "lean_archive_bytes", "formal_manifest_sha256", "package_revisions", "executable_sha256"]
    manifest = {
        "session_id": "sess-20261211-2239-0366", "baseline_commit": BASE,
        "status": "UNVERIFIED", "scope": "actual finite numerical collision test and horizon counts only",
        "registered_H2_proved": False, "root_proved": False, "stock_verdict": None,
        **{key: previous[key] for key in runtime_keys},
        "dependency_provenance_sha256": sha((target / "dependency-provenance.json").read_bytes()),
        "source_inventory_sha256": sha((target / "source_inventory.py").read_bytes()),
        "sources": sources,
        "audit_names": {row["module"]: [item["name"] for item in row["inventory"]["public_declarations"]] for row in sources},
        "canonical_snapshot": {
            "repository": "lefttosolve2/open-math-agents", "commit": "c402d45437f2f11cb720807e8a6cdc48af5c9553",
            "observation_source": "Parent session read-only snapshot recorded in the atomic claim; historical metadata only.",
            "canonical_lookup_in_this_workflow": False, "registered_stock_checker_run": False,
        },
        "attribution": ["W96/W9061606", "3727", "6b31", "4c82", "e7c4", "polarized-9c42", "cca8", "c022", "7759", "l8f5", "0366"],
        "expected_dependency_modules": 31, "expected_target_modules": 35,
        "expected_generated_public_reports": public_count, "expected_original_compile_reports": print_count,
        "expected_setup_and_proof_command_count": 109,
        "source_extraction_command": "separately recorded original extractor, exact original inputs/output and all raw streams",
    }
    output = target / "source-bindings.json"
    output.write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"modules": len(sources), "generated_public_reports": public_count,
                      "original_compile_reports": print_count, "source_bindings_bytes": output.stat().st_size,
                      "source_bindings_sha256": sha(output.read_bytes()), "Lean_executed": False}, indent=2))


if __name__ == "__main__":
    main()
