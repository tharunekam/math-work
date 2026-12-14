#!/usr/bin/env python3
"""Bounded static and rejection checks. These are not Lean verification receipts."""
import argparse
import ast
import copy
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import Recorder, binding, write_json
from contracts import endpoint_contract
from run import axiom_reports
from schema import byte_binding, originals, source_gate

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repository", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    repo = args.repository.resolve()
    rec = Recorder(args.output)
    checks = []
    for path in HERE.glob("*.py"):
        ast.parse(path.read_text())
        checks.append({"check": "python_syntax", "path": path.name, **binding(path)})
    workflow = json.loads((HERE / "workflow.draft.json").read_bytes())
    assert workflow["permissions"] == {"contents": "read"}
    assert not (HERE / "active.json").exists(), "Selfcheck expects an inactive harness"
    embedded = workflow["jobs"]["support"]["steps"][1]["run"]
    ast.parse(embedded.split("<<'PYCODE'\n", 1)[1].rsplit("\nPYCODE", 1)[0])
    checks.append({"check": "inactive_workflow_and_embedded_python", "passed": True})
    for name in ("prepare.py", "freeze.py", "run.py"):
        rec.run("help-" + name, [sys.executable, "-I", HERE / name, "--help"], cwd=repo, timeout=30)
    available = {row["module"] for row in originals()}
    spec = json.loads((HERE / "specs/reflection-and-rows.json").read_bytes())
    for row in spec["modules"]:
        path = repo / row["path"]
        source_gate(path.read_bytes(), available, row["path"])
        checks.append({"check": "source_gate", "path": row["path"], **binding(path)})
        available.add(row["module"])
    contract = repo / spec["contract_path"]
    source_gate(contract.read_bytes(), available, spec["contract_path"])
    checks.append({"check": "independent_support_contract_source_gate", **binding(contract)})
    for row in originals():
        data = subprocess.check_output(["git", "-C", str(repo), "show", "HEAD:" + row["path"]], timeout=60)
        assert all(byte_binding(data)[k] == row[k] for k in ("bytes", "sha256", "git_blob"))
    checks.append({"check": "four_original_cab699_source_bindings", "passed": True})
    full, names = endpoint_contract(["E128Session46fb.TwoRows"],
        "E128Session46fb.donor", "E128Session46fb.transfer")
    source_gate(full.encode(), available, "synthetic full endpoint contract")
    assert len(names) == 5 and "(2 / 5 : ℝ)" in full and "ImageRegion (2 : Fin 4)" in full
    checks.append({"check": "full_endpoint_contract_generation_only", "passed": True, "Lean_checked": False})
    name, line = "E128Expected46fb.fixture_only", 7
    message = {"severity": "information", "fileName": "E128AxiomAudit46fb.lean",
               "pos": {"line": line, "column": 0},
               "data": "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"}

    def encoded(m):
        return (json.dumps(m) + "\n").encode()

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert axiom_reports(encoded(message), "E128AxiomAudit46fb.lean", {name: line}, allowed)[name] == sorted(allowed)
    invalid = []
    for label, field, value in [("wrong_name", "data", "'different' depends on axioms: []"),
                                ("unapproved_axiom", "data", "'" + name + "' depends on axioms: [sorryAx]"),
                                ("warning", "severity", "warning"),
                                ("wrong_file", "fileName", "Different.lean"),
                                ("wrong_position", "pos", {"line": line + 1, "column": 0})]:
        changed = copy.deepcopy(message)
        changed[field] = value
        invalid.append((label, encoded(changed)))
    invalid += [("duplicate", encoded(message) * 2), ("missing", b""),
                ("non_JSON", b"forged successful Lean output\n")]
    for label, raw in invalid:
        try:
            axiom_reports(raw, "E128AxiomAudit46fb.lean", {name: line}, allowed)
        except (ValueError, KeyError, TypeError):
            checks.append({"check": "synthetic_axiom_parser_rejection", "case": label, "rejected": True})
        else:
            raise AssertionError("Parser accepted invalid fixture " + label)
    for bad in ["theorem x : False := by sorry", "axiom fake : False", "by native_decide",
                "set_option warningAsError false", "set_option Elab.async true",
                "macro_rules | `($x) => `(True)"]:
        try:
            source_gate(bad.encode(), available, "synthetic invalid source")
        except ValueError:
            pass
        else:
            raise AssertionError("Source gate accepted invalid fixture " + bad)
    checks.append({"check": "six_unapproved_source_constructs_rejected", "passed": True})
    record, out, err = rec.run("real-nonzero-raw-bytes", [sys.executable, "-c",
        "import sys;sys.stdout.buffer.write(bytes([0,13,10,255]));sys.stderr.buffer.write(b'raw\\r\\n');sys.exit(7)"],
        cwd=repo, timeout=30, required=False)
    assert record["exit_code"] == 7 and out == bytes([0, 13, 10, 255]) and err == b"raw\r\n"
    checks.append({"check": "actual_nonzero_and_byte_preservation", "passed": True})
    record, _, _ = rec.run("real-timeout", [sys.executable, "-c", "import time;time.sleep(5)"],
        cwd=repo, timeout=0.1, required=False)
    assert record.get("timed_out") and record["exit_code"] != 0
    checks.append({"check": "actual_timeout_termination", "passed": True})
    result = {"status": "static_and_rejection_checks_passed", "Lean_executed": False,
              "proof_acceptance": False, "synthetic_parser_fixtures_only": True, "checks": checks}
    write_json(rec.root / "result.json", result)
    rec.index()
    print(json.dumps({"checks": len(checks), "status": result["status"], "Lean_executed": False}))


if __name__ == "__main__":
    main()
