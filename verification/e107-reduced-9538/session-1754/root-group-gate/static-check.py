#!/usr/bin/env python3
"""Source/schema checks only; never a Lean or original-archive verification."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
INPUTS = Path("/workspace/scratch/dd8908015711/session1754/root-group-inputs")
DRIVER = HERE / "root-group-check.py"

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

ast.parse(DRIVER.read_text(encoding="utf-8"), filename=str(DRIVER))
spec = importlib.util.spec_from_file_location("root_group_gate", DRIVER)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
request = read(HERE / "request.json")
assert request["enabled"] is False
graph_data = (INPUTS / "source-graph.json").read_bytes()
gate.pin(graph_data, request["source_graph"], "source graph")
graph = json.loads(graph_data)
rows = {row["module"]: row for row in graph["modules"]}
new = [q["module"] for q in request["quadrants"]] + [
    request["assembly"]["module"], request["audit"]["module"]]
assert len(rows) == 75 and len(set(new)) == 6
expected_reused = set(rows) - set(new)
assert len(expected_reused) == 69
assert [g["group"] for g in request["groups"]] == list(gate.GROUP_IDS)
assert all(g["artifact"] is None and not g["exports"] for g in request["groups"])
assert request["runtime_setup"] is None and request["canonical_cohort"] is None
summaries = {}
input_ids = {}
chosen = {}
cohorts = []
candidate_checks = 0
for group in gate.GROUP_IDS:
    folder = INPUTS / ("group" + str(group))
    summary_bytes = (folder / "summary.json").read_bytes()
    report_bytes = (folder / "acceptance.json").read_bytes()
    s, report = json.loads(summary_bytes), json.loads(report_bytes)
    assert report["complete"] is True and report["group" + str(group) + "_closed"] is True
    assert report["summary_sha256"] == identity(summary_bytes)["sha256"]
    assert s["complete"] is True and s["group" + str(group) + "_closed"] is True
    assert s["stock_sequence_accepted"] is True and s["strict_native_sequence_accepted"] is True
    provider = {"group": group, "artifact": {"sha256": report["artifact_sha256"]},
                "receipt": {"sha256": identity(summary_bytes)["sha256"]}}
    canonical_choices = {
        name: {"family": s["native_canonical_inputs"][name]["objects"],
               "group": group, "canonical_seed": True}
        for name in request["canonical"]
    }
    origin = gate.validate_cohort(report, request["canonical"], canonical_choices, provider, s, "root")
    cohorts.append({"group": group, "origin_binding": origin, "canonical_count": len(canonical_choices)})
    input_ids[str(group)] = {"summary": identity(summary_bytes), "independent_report": identity(report_bytes)}
    records = dict(s["native_canonical_inputs"])
    records.update({name: row for name, row in s["native"].items() if name in expected_reused})
    for name, row in records.items():
        assert name in expected_reused
        assert row["source"] == {k: rows[name][k] for k in ("bytes", "sha256", "git_blob")}
        gate.loader_parts(name, row["objects"])
        if name not in request["canonical"]:
            assert set(row["imports"]) == set(rows[name]["imports"])
            assert row["complete"] is True
            assert all(row[k]["completed"] is True and row[k]["exit_code"] == 0 for k in ("compiler", "kernel"))
            candidate_checks += 1
        if name in chosen:
            assert chosen[name]["objects"] == row["objects"]
        else:
            chosen[name] = row
    summaries[group] = s
assert set(chosen) == expected_reused
direct_edges = 0
for name, row in chosen.items():
    if name in request["canonical"]:
        continue
    for dep, binding in row["imports"].items():
        assert binding["objects"] == chosen[dep]["objects"]
        direct_edges += 1
# Check that an explicitly altered origin is rejected; no altered input is accepted or archived as evidence.
bad = dict(report, artifact_sha256="0" * 64)
try:
    gate.validate_cohort(bad, request["canonical"], canonical_choices, provider, s, "root")
except ValueError:
    pass
else:
    raise AssertionError("Wrong original artifact origin was accepted")
names, audit = gate.audit_source(request)
assert len(names) == 6
gate.pin(audit, request["audit"], "deterministic literal audit")
root = Path(tempfile.mkdtemp(prefix="disabled-check-", dir=HERE))
argv = [sys.executable, str(DRIVER), "--request", str(HERE / "request.json"),
        "--evidence", str(root / "unused-evidence"), "--artifacts", str(root / "unused-artifacts"),
        "--formal", str(root / "unused-formal"), "--lean-bin", str(root / "unused-runtime"),
        "--output", str(root / "result")]
proc = subprocess.run(argv, capture_output=True)
(root / "stdout").write_bytes(proc.stdout)
(root / "stderr").write_bytes(proc.stderr)
disabled = read(root / "result/result.json")
assert proc.returncode == 2 and disabled["status"] == "DISABLED_UNBOUND"
assert disabled["complete"] is False and disabled["commands"] == [] and proc.stderr == b""
receipt = {
    "schema": "e107-original-group-gate-static-check-v1",
    "complete": True, "scope": "PYTHON_SYNTAX_DISABLED_PATH_AND_ACTUAL_ORIGINAL_SUMMARY_SCHEMAS",
    "python": sys.version, "driver": identity(DRIVER.read_bytes()),
    "request": identity((HERE / "request.json").read_bytes()),
    "check_script": identity(Path(__file__).read_bytes()),
    "source_graph": identity(graph_data), "source_graph_modules": 75,
    "reused_module_union": 69, "new_module_names": new,
    "selected_candidate_records_checked": candidate_checks,
    "chosen_direct_import_family_edges_checked": direct_edges,
    "full_family_mismatches": [], "canonical_cohorts_checked": cohorts,
    "original_inputs": input_ids,
    "literal_audit_identity": identity(audit), "literal_contracts": 6,
    "wrong_origin_rejected": True,
    "disabled_execution": {"argv": argv, "exit_code": proc.returncode,
                           "stdout": identity(proc.stdout), "stderr": identity(proc.stderr),
                           "result": identity((root / "result/result.json").read_bytes())},
    "original_zip_reauthentication_performed": False,
    "lean_compilation_performed": False, "kernel_replay_performed": False,
    "full_gate_executed": False, "workflow_activated": False,
    "limitation": "Reads already authenticated summary/report text; complete original ZIP/API/runtime bindings remain mandatory in the enabled gate."
}
(HERE / "static-check.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
print(json.dumps({k: receipt[k] for k in ("complete", "reused_module_union",
                                        "chosen_direct_import_family_edges_checked", "full_gate_executed")}))
