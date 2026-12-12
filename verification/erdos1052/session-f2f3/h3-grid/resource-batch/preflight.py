#!/usr/bin/env python3
"""Inert exact314-row preflight: no Lean, activation, network, or Git mutation."""
import ast
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
OUT = HERE / "preflight"
PILOT = HERE.parent / "resource-retry"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def declarations(tree):
    result = {}
    def walk(node, prefix=""):
        for item in getattr(node, "body", []):
            if isinstance(item, (ast.FunctionDef, ast.ClassDef)):
                name = prefix + item.name
                result[name] = item
                walk(item, name + ".")
    walk(tree)
    return result


def dump(node):
    return ast.dump(node, include_attributes=False)


def main():
    OUT.mkdir(exist_ok=True)
    assert sha(PILOT / "check.py") == "e529027bb57b02a37cd39a41c32019fde66e43444afce0ca92692083ee7362fa"
    assert sha(PILOT / "collect.py") == "211832171c1be7e04ebc56f055b6523fa264af6baee174a1549926e66e516601"
    original = declarations(ast.parse((PILOT / "check.py").read_text()))
    batch = declarations(ast.parse((HERE / "check.py").read_text()))
    preserved = {}
    for name in ("require", "sha", "save", "utc", "git", "safe_path", "request", "clean_comments",
                 "load_inputs", "bounded", "axiom_reports", "host_environment", "Replay.command",
                 "Replay.module", "Replay.row", "Replay.finish"):
        preserved[name] = dump(original[name]) == dump(batch[name])
    preserved["Replay.block_except_explicit_block_range"] = (
        [dump(n) for n in original["Replay.block"].body[1:]] ==
        [dump(n) for n in batch["Replay.block"].body[1:]])
    assert all(preserved.values()), preserved
    old_collector = ast.parse((PILOT / "collect.py").read_text())
    new_collector = ast.parse((HERE / "collect.py").read_text())
    old_declarations, new_declarations = declarations(old_collector), declarations(new_collector)
    collector_preserved = {
        name: dump(old_declarations[name]) == dump(new_declarations[name])
        for name in ("main.command", "main.verify_module")}
    def row_gate(tree):
        loop = [n for n in ast.walk(tree) if isinstance(n, ast.For)
                and ast.unparse(n.target) == "index" and ast.unparse(n.iter) == "expected"]
        assert len(loop) == 1
        attempts = [n for n in loop[0].body if isinstance(n, ast.Try)]
        assert len(attempts) == 1
        return attempts[0]
    collector_preserved["exact_row_type_axiom_kernel_verification_try"] = dump(row_gate(old_collector)) == dump(row_gate(new_collector))
    def host_gate(path):
        source = path.read_text()
        start = source.index('            host = json.load(archive.extractfile("host-environment.json"))')
        end = source.index('            state = json.load(archive.extractfile("state.json"))', start)
        return source[start:end]
    collector_preserved["complete_raw_host_capacity_derivation"] = host_gate(PILOT / "collect.py") == host_gate(HERE / "collect.py")
    assert all(collector_preserved.values()), collector_preserved
    assert json.loads((HERE / "launch.json").read_text())["enabled"] is False
    commands = []
    relative = str(HERE.relative_to(ROOT))
    cases = [
        ("configure", [relative + "/check.py", "configure", "--request", relative + "/request.json"], 0),
        ("plan", [relative + "/check.py", "plan", "--request", relative + "/request.json",
                  "--input", str(HERE.parent / "local-inputs")], 0),
        ("disabled-host", [relative + "/check.py", "host", "--request", relative + "/request.json",
                           "--out", str(OUT / "must-not-start")], 1),
        ("collector-rejects-old-pilot", [relative + "/collect.py", "--request", relative + "/request.json",
            "--input", str(HERE.parent / "local-inputs"),
            "--api-metadata", str(PILOT / "run-48907973986/api-artifacts.json"),
            "--zip-directory", str(PILOT / "run-48907973986"),
            "--expected-run-id", "48907973986", "--expected-attempt", "1",
            "--expected-harness-commit", "22a29c424bc0979bc16550e4528921f4287fd82c",
            "--out", str(OUT / "must-not-authenticate-old-pilot.json")], 1),
    ]
    for label, tail, expected_code in cases:
        argv = [sys.executable, "-I", *tail]
        started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        before = time.monotonic()
        process = subprocess.run(argv, cwd=ROOT, capture_output=True, timeout=180)
        streams = {}
        for name, raw in (("stdout", process.stdout), ("stderr", process.stderr)):
            path = OUT / (label + "." + name)
            path.write_bytes(raw)
            streams[name] = {"path": str(path.relative_to(HERE)), "bytes": len(raw), "sha256": sha(path)}
        commands.append({"label": label, "argv": argv, "cwd": str(ROOT), "started_utc": started,
                         "seconds": round(time.monotonic() - before, 6), "exit_code": process.returncode,
                         "expected_exit_code": expected_code, **streams})
        assert process.returncode == expected_code, (label, process.stdout, process.stderr)
        if label == "configure":
            assert process.stdout == b"enabled=false\n"
        elif label == "plan":
            assert b"row_count=314\n" in process.stdout
            values = dict(line.split("=", 1) for line in process.stdout.decode().splitlines())
            assert json.loads(values["matrix"]) == {"include": [{"shard": i} for i in range(24)]}
            assert json.loads(values["row_indices"]) == json.loads((HERE / "claim.json").read_text())["selected_indices"]
        elif label == "disabled-host":
            assert b"batch launch is disabled" in process.stderr and not (OUT / "must-not-start").exists()
        else:
            assert b"at least one API-authenticated batch checkpoint" in process.stderr
            assert not (OUT / "must-not-authenticate-old-pilot.json").exists()
    namespace = {"__name__": "inert_batch_preflight_import", "__file__": str(HERE / "check.py")}
    exec(compile((HERE / "check.py").read_text(), str(HERE / "check.py"), "exec"), namespace)
    request = namespace["request"](HERE / "request.json")
    selected = json.loads((HERE / "claim.json").read_text())["selected_indices"]
    assigned = {str(i): namespace["selection"](request, 842, i) for i in range(24)}
    flattened = [i for rows in assigned.values() for i in rows]
    assert len(flattened) == len(set(flattened)) == 314 and sorted(flattened) == selected
    assert sorted(map(len, assigned.values())) == [13] * 22 + [14] * 2
    host = namespace["host_environment"](OUT, "local-host-inspection.json", enforce=False)
    workflow = ROOT / ".github/workflows/erdos1052-h3-batch-f2f3.yml"
    workflow_source = workflow.read_text()
    assert "max-parallel: 12" in workflow_source
    assert workflow_source.count('--block 0') == workflow_source.count('--block 1') == 1
    assert "cancel-in-progress: false" in workflow_source
    assert "workflow_dispatch" not in workflow_source
    files = namespace["preserved_input_names"]() + ["preflight.py"]
    report = {"schema_version": 1, "session_id": "sess-20261211-2242-f2f3",
              "status": "INERT_PREFLIGHT_PASSED", "proof_executed": False, "activated": False,
              "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "source_commit": namespace["SOURCE_COMMIT"], "claim_commit": namespace["CLAIM_COMMIT"],
              "selected_count": 314, "validated_complete_original_source_count": 842,
              "assignments": assigned, "commands": commands,
              "unchanged_pilot_producer_gates_ast": preserved,
              "unchanged_pilot_collector_proof_gates_ast": collector_preserved,
              "input_sha256": {name: sha(HERE / name) for name in files},
              "workflow_sha256": sha(workflow),
              "host_reader_exercised_without_enforcement": True,
              "local_capacity_ok": host["capacity_ok"], "stock_verdict": None, "whole_H3_proved": False}
    (OUT / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "selected_count": 314,
                      "all842_original_sources_validated": True, "producer_gates": preserved,
                      "collector_gates": collector_preserved, "proof_executed": False,
                      "activated": False, "receipt_sha256": sha(OUT / "receipt.json")}, indent=2))


if __name__ == "__main__":
    main()
