#!/usr/bin/env python3
"""Exercise scheduling decisions with labeled stubs; never invoke Lean or accept a proof.

Only the source scheduler is called. No compile ledger, axiom report, or
successful research-helper receipt is manufactured. Temporary skip logs are
removed after each case. The report records control behavior, not compilation.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

sys.dont_write_bytecode = True


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    packet = args.packet.resolve()
    spec = importlib.util.spec_from_file_location("diagnostic_control_driver", packet / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    data = driver.request(packet)
    names = driver.MODULES
    cases = [
        ("concrete_failure_independents_continue", {"ConcreteCatalog35Review"}, set(), 178, 100, 200, 2),
        ("physical_failure_blocks_two_dependents", {"PhysicalSymmetry35Review"},
         {"PhysicalBudgetNormalization35Review", "PatternNormalization35Review"}, 112, 100, 200, 2),
        ("geometry_failure_retains_two_independents", {"Geometry35"},
         set(names) - {"Geometry35", "Component35Review", "BudgetNormalization35Review"}, 45, 100, 200, 2),
        ("expired_global_module_deadline", set(), set(names), 0, 200, 100, 2),
        ("disk_reserve_blocks_invocation", set(), set(names), 0, 100, 200, 0),
    ]
    results = []
    for label, failures, expected_skips, report_count, now, deadline, disk_factor in cases:
        invoked = []
        with tempfile.TemporaryDirectory(prefix="bridge-v2-scheduler-control-", dir=packet.parent) as temporary:
            output = Path(temporary)

            def fake_compile(lean, name, source, out, env, cap, actual_deadline):
                assert lean == "CONTROL_STUB_NO_LEAN"
                assert actual_deadline == deadline
                assert cap == driver.MODULE_SECONDS[name]
                invoked.append(name)
                return {"module": name, "kernel_compile_success": name not in failures,
                        "source_sha256": sha(source), "exit_code": 1 if name in failures else 0,
                        "control_only_stub": True}

            with patch.object(driver, "compile_one", fake_compile), \
                 patch.object(driver.time, "monotonic", return_value=now), \
                 patch.object(driver.shutil, "disk_usage", return_value=SimpleNamespace(free=driver.RESERVE_BYTES * disk_factor)):
                rows = list(driver.module_results("CONTROL_STUB_NO_LEAN", data["modules"],
                                                  packet, output, {}, deadline))
            assert [row["module"] for row in rows] == names
            skipped = {row["module"] for row in rows if row["scheduler_action"] == "skip"}
            assert skipped == expected_skips
            assert invoked == [name for name in names if name not in expected_skips]
            assert all(row["kernel_compile_success"] is False and row["exit_code"] == 125
                       for row in rows if row["scheduler_action"] == "skip")
            assert all(row["kernel_compile_success"] is False
                       for row in rows if row["module"] in failures)
            successful = {row["module"] for row in rows if row["kernel_compile_success"] is True}
            assert successful != set(names), "No full-success fixture is permitted"
            chosen = [module for module in data["modules"] if module["name"] in successful]
            for module in chosen:
                assert set(module["local_imports"]) <= successful
            audit = driver.audit_source({"modules": chosen})
            assert re.findall(r"^import (\S+)$", audit, re.M) == [m["name"] for m in chosen]
            expected_reports = [n for m in chosen for n in m["declarations"]]
            assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == expected_reports
            assert len(expected_reports) == report_count
            assert all(module not in successful for module in expected_skips | failures)
            assert not (output / "research-helper-receipt.json").exists()
            for row in rows:
                if row["scheduler_action"] == "skip":
                    assert sha(output / (row["module"] + ".jsonl")) == row["stdout_sha256"]
                    assert sha(output / (row["module"] + ".stderr.log")) == row["stderr_sha256"]
                    assert row["source_sha256"] == driver.MODULE_HASHES[row["module"]]
                    if row["stopped_for"] == "failed_local_dependencies":
                        assert row["blocked_by"]
                        assert all(dep not in successful for dep in row["blocked_by"])
            results.append({"case": label, "all_twelve_rows_recorded": True,
                            "stub_invocations": invoked, "explicit_false_skips": sorted(skipped),
                            "simulated_failures": sorted(failures),
                            "partial_audit_requested_reports": report_count,
                            "dependency_closure_preserved": True,
                            "incomplete_source_pass": True,
                            "real_lean_invocations": 0, "proof_receipts_created": 0})
    result = {"status": "OFFLINE_DIAGNOSTIC_SCHEDULER_CONTROLS_PASSED_NOT_LEAN_CHECKED",
              "checked_utc": datetime.now(timezone.utc).isoformat(),
              "driver_sha256": sha(packet / "run_hosted.py"),
              "request_sha256": sha(packet / "helper-request.json"),
              "control_script_sha256": sha(Path(__file__)), "cases": results,
              "real_lean_invocations": 0, "network_requests": 0,
              "proof_receipts_created": 0, "kernel_checked": False,
              "official_checked": False, "full_root_accepted": False,
              "scope": "Labeled scheduler stubs and generated audit-source selection only; no compiler, axiom evidence, or proof acceptance is simulated as genuine."}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
