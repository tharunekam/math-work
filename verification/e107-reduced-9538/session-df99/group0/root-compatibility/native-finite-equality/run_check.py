#!/usr/bin/env python3
"""Run pinned Lean and its kernel replayer on the extracted finite tables."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).resolve().parent
EXPECTED_LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    manifest = json.loads((ROOT / "extraction-manifest.json").read_text())
    for name in ("original", "compacted", "generated_lean"):
        assert sha(Path(manifest[name]["path"])) == manifest[name]["sha256"], name
    receipt = {
        "session_id": manifest["session_id"],
        "scope": manifest["scope"],
        "canonical_root_import_closure_checked": False,
        "official_stock_checker_accepted": False,
        "geometric_problem_proved": False,
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "cwd": str(ROOT),
        "extraction_manifest_sha256": sha(ROOT / "extraction-manifest.json"),
        "commands": [],
    }

    def save() -> None:
        (ROOT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(label: str, args: list[str], extra_env: dict[str, str] | None = None) -> dict:
        env = os.environ.copy()
        if extra_env:
            env.update(extra_env)
        started = datetime.now(timezone.utc)
        try:
            result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True,
                                    text=True, timeout=600, check=False)
            output, error, code = result.stdout, result.stderr, result.returncode
        except subprocess.TimeoutExpired as exc:
            output = exc.stdout or b""
            error = exc.stderr or b""
            output = output.decode(errors="replace") if isinstance(output, bytes) else output
            error = error.decode(errors="replace") if isinstance(error, bytes) else error
            error += "\nTimed out after 600 seconds.\n"
            code = 124
        stdout_path, stderr_path = ROOT / (label + ".stdout"), ROOT / (label + ".stderr")
        stdout_path.write_text(output)
        stderr_path.write_text(error)
        entry = {
            "label": label, "argv": args, "extra_environment": extra_env or {},
            "started_utc": started.isoformat(),
            "elapsed_seconds": (datetime.now(timezone.utc) - started).total_seconds(),
            "exit_code": code,
            "stdout": {"file": stdout_path.name, "sha256": sha(stdout_path)},
            "stderr": {"file": stderr_path.name, "sha256": sha(stderr_path)},
        }
        receipt["commands"].append(entry)
        save()
        print(json.dumps({"label": label, "exit_code": code,
                          "elapsed_seconds": entry["elapsed_seconds"]}), flush=True)
        return {"entry": entry, "stdout": output, "stderr": error}

    version = run("lean-version", ["lean", "--version"])
    assert version["entry"]["exit_code"] == 0
    assert "version 4.33.1," in version["stdout"]
    assert EXPECTED_LEAN_COMMIT in version["stdout"]
    receipt["lean_version"] = version["stdout"].strip()
    compile_result = run("compile", [
        "lean", "--root=.", "-j1", "-M2048", "-DElab.async=false",
        "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "--json", "-o", "TableEquality.olean", "TableEquality.lean",
    ])
    if compile_result["entry"]["exit_code"]:
        receipt["status"] = "COMPILATION_FAILED"
        save()
        return 1
    diagnostics = [json.loads(line) for line in compile_result["stdout"].splitlines() if line]
    assert all(item["severity"] == "information" for item in diagnostics), diagnostics
    axioms = {}
    for item in diagnostics:
        data = item["data"]
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", data)
        if match:
            deps = [] if not match[2] else [s.strip() for s in match[2].split(",")]
            assert set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, deps
            axioms[match[1]] = deps
            continue
        match = re.fullmatch(r"'([^']+)' does not depend on any axioms", data)
        assert match, data
        axioms[match[1]] = []
    assert len(axioms) == 8, axioms
    receipt["reported_axioms"] = axioms
    checker_result = run("kernel", ["leanchecker", "-v", "TableEquality"], {"LEAN_PATH": "."})
    receipt["status"] = "FINITE_EXTRACTION_KERNEL_VERIFIED" if checker_result["entry"]["exit_code"] == 0 else "KERNEL_REPLAY_FAILED"
    receipt["generated_outputs"] = {
        path.name: {"bytes": path.stat().st_size, "sha256": sha(path)}
        for path in sorted(ROOT.glob("TableEquality.*")) if path.is_file()
    }
    for name in ("original", "compacted", "generated_lean"):
        assert sha(Path(manifest[name]["path"])) == manifest[name]["sha256"], name
    receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
    save()
    return 0 if checker_result["entry"]["exit_code"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
