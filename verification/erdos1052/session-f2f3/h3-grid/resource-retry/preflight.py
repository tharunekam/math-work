#!/usr/bin/env python3
"""Inert local checks: no Lean execution, network, checkout mutation, or activation."""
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


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def declarations(tree):
    result = {}
    for item in tree.body:
        if isinstance(item, ast.FunctionDef):
            result[item.name] = item
        elif isinstance(item, ast.ClassDef):
            for member in item.body:
                if isinstance(member, ast.FunctionDef):
                    result[item.name + "." + member.name] = member
    return result


def main():
    OUT.mkdir(exist_ok=True)
    original = HERE.parent / "original-harness/check.py"
    assert sha(original) == "edc1a7def0265141d1aa27c6a5b3159e842890af9d3bb407d96e250808d98045"
    a = declarations(ast.parse(original.read_text()))
    b = declarations(ast.parse((HERE / "check.py").read_text()))
    preserved = {}
    for name in ("clean_comments", "axiom_reports", "Replay.command", "Replay.finish"):
        preserved[name] = ast.dump(a[name], include_attributes=False) == ast.dump(b[name], include_attributes=False)
    for name in ("load_inputs", "Replay.module", "Replay.row"):
        new = ast.unparse(b[name]).replace("SOURCE_SESSION", "SESSION").replace("f'-M{LEAN_HEAP_MIB}'", "'-M3500'")
        preserved[name] = ast.unparse(a[name]) == new
    assert all(preserved.values()), preserved
    assert json.loads((HERE / "launch.json").read_text())["enabled"] is False
    commands = []
    relative = str(HERE.relative_to(ROOT))
    for label, extra, expected_code in (
            ("configure", [], 0),
            ("plan", ["--input", str(HERE.parent / "local-inputs")], 0),
            ("disabled-host", ["--out", str(OUT / "must-not-start")], 1)):
        command = "host" if label == "disabled-host" else label
        argv = [sys.executable, "-I", relative + "/check.py", command,
                "--request", relative + "/request.json", *extra]
        started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        before = time.monotonic()
        p = subprocess.run(argv, cwd=ROOT, capture_output=True, timeout=180)
        streams = {}
        for name, raw in (("stdout", p.stdout), ("stderr", p.stderr)):
            path = OUT / (label + "." + name)
            path.write_bytes(raw)
            streams[name] = {"path": str(path.relative_to(HERE)), "bytes": len(raw), "sha256": sha(path)}
        commands.append({"label": label, "argv": argv, "cwd": str(ROOT), "started_utc": started,
                         "seconds": round(time.monotonic() - before, 6), "exit_code": p.returncode,
                         "expected_exit_code": expected_code, **streams})
        assert p.returncode == expected_code, (label, p.stdout, p.stderr)
        if label == "configure":
            assert p.stdout == b"enabled=false\n"
        elif label == "plan":
            assert b'row_indices=[539]\n' in p.stdout and b'row_count=1\n' in p.stdout
        else:
            assert b"retry launch is disabled" in p.stderr and not (OUT / "must-not-start").exists()
    # Exercise the real cgroup/meminfo reader without requiring local host capacity.
    namespace = {"__name__": "inert_preflight_import", "__file__": str(HERE / "check.py")}
    exec(compile((HERE / "check.py").read_text(), str(HERE / "check.py"), "exec"), namespace)
    host = namespace["host_environment"](OUT, "local-host-inspection.json", enforce=False)
    files = ["check.py", "selection.json", "launch.json", "request.json", "install-lean.sh",
             "evidence/original-s11-block-3.tar.gz", "preflight.py"]
    report = {"schema_version": 1, "session_id": "sess-20261211-2242-f2f3",
              "status": "INERT_PREFLIGHT_PASSED", "proof_executed": False, "activated": False,
              "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
              "selected_indices": [539], "commands": commands,
              "preserved_proof_gates_modulo_heap_argument_and_source_session_name": preserved,
              "input_sha256": {name: sha(HERE / name) for name in files},
              "workflow_sha256": sha(ROOT / ".github/workflows/erdos1052-h3-retry-f2f3.yml"),
              "host_reader_exercised_without_enforcement": True,
              "local_capacity_ok": host["capacity_ok"], "stock_verdict": None}
    (OUT / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
