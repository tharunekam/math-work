#!/usr/bin/env python3
"""Compile the four bounded Sharp packing modules with source-bound receipts."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_one(source, build, environment, memory, timeout):
    module = source.stem
    command = ["lean", "-j1", f"-M{memory}", "-DwarningAsError=true", "-o",
               str(build / (module + ".olean")), str(source)]
    out_path, err_path = (build / (module + suffix) for suffix in (".stdout.txt", ".stderr.txt"))
    source_hash = sha(source)
    started = time.monotonic()
    pid = os.fork()
    if pid == 0:
        os.setsid()
        os.chdir(source.parent)
        with out_path.open("wb") as out, err_path.open("wb") as err:
            os.dup2(out.fileno(), 1)
            os.dup2(err.fileno(), 2)
            os.execvpe(command[0], command, environment)
        os._exit(127)
    timed_out = False
    while True:
        finished, status, usage = os.wait4(pid, os.WNOHANG)
        if finished:
            break
        if time.monotonic() - started > timeout:
            timed_out = True
            os.killpg(pid, signal.SIGKILL)
            _, status, usage = os.wait4(pid, 0)
            break
        time.sleep(0.02)
    text = re.sub(r"/\-.*?\-/", "", source.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    row = {"module": module, "command": command, "cwd": str(source.parent),
           "source_sha256": source_hash, "source_unchanged_during_compile": sha(source) == source_hash,
           "source_bytes": source.stat().st_size,
           "exit_status": os.waitstatus_to_exitcode(status), "timed_out": timed_out,
           "elapsed_seconds": round(time.monotonic() - started, 6), "peak_rss_kib": usage.ru_maxrss,
           "stdout": out_path.read_text(), "stderr": err_path.read_text(),
           "forbidden_tokens_outside_comments": re.findall(
               r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", text)}
    if row["exit_status"] == 0:
        row["olean_sha256"] = sha(build / (module + ".olean"))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--memory-mib", type=int, choices=(2048, 4096, 6144), default=4096)
    parser.add_argument("--aggregate", action="store_true",
                        help="Compile identical source bodies once to avoid repeated heavy imports")
    parser.add_argument("--timeout-seconds", type=int, default=50)
    parser.add_argument("--build", type=Path,
                        default=Path("/workspace/scratch/0cb2449a39b6/audit/sharp-packing-build"))
    options = parser.parse_args()
    if not 1 <= options.timeout_seconds <= 240:
        parser.error("Wall timeout must be between 1 and 240 seconds")
    root = Path(__file__).resolve().parent
    run = root.parents[1]
    workspace = Path("/workspace/scratch/0cb2449a39b6")
    main_build = workspace / "audit/seven-sharp-build"
    fermat_build = workspace / "audit/fermat-composite-build"
    bridge_build = workspace / "lean-env/w43-bridge/build"
    generated = root / "pilot_generated"
    manifest_path = generated / "packing.json"
    manifest = json.loads(manifest_path.read_text())
    if sha(root / "generate_pilot.py") != manifest["generator_sha256"]:
        raise ValueError("Packing generator changed after generation")
    if sha(root / "SharpPacking.lean") != manifest["decoder_source_sha256"]:
        raise ValueError("Decoder changed after generation")
    for part in manifest["parts"]:
        if sha(generated / (part["module"] + ".lean")) != part["source_sha256"]:
            raise ValueError("Generated proof changed after generation")
    base_source = run / "optimized/SevenHigh.lean"
    base_receipt_path = run / "optimized/SevenHigh.compile.receipt.json"
    base_receipt = json.loads(base_receipt_path.read_text())
    if base_receipt["exit_code"] != 0 or sha(base_source) != base_receipt["source_sha256"]:
        raise ValueError("The imported SevenHigh source lacks a matching passing receipt")
    build = options.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ)
    environment["LEAN_PATH"] = ":".join(map(str, (build, main_build, fermat_build, bridge_build))) + ":" + environment.get("LEAN_PATH", "")
    sources = [root / "SharpPacking.lean"] + [generated / (part["module"] + ".lean") for part in manifest["parts"]]
    original_sources = {str(path.relative_to(root)): sha(path) for path in sources}
    if options.aggregate:
        # Imports are the only removed lines. Definition and theorem bodies,
        # names, options, comments, and axiom audits remain byte-for-byte intact.
        aggregate = root / "SharpPackingPilotAll.lean"
        body = ["import SevenHigh\n"]
        for path in sources:
            body.append("\n-- Source section: " + path.name + "\n")
            body.append(re.sub(r"^import [^\n]+\n", "", path.read_text(), flags=re.M))
        aggregate.write_text("".join(body))
        sources = [aggregate]
    rows = []
    for source in sources:
        row = compile_one(source, build, environment, options.memory_mib, options.timeout_seconds)
        rows.append(row)
        print(json.dumps({k: row[k] for k in ("module", "exit_status", "elapsed_seconds", "peak_rss_kib", "stdout", "stderr")}), flush=True)
        if (row["exit_status"] or row["timed_out"] or row["forbidden_tokens_outside_comments"]
                or not row["source_unchanged_during_compile"]):
            break
    output = "\n".join(row["stdout"] for row in rows)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    free = re.findall(r"'([^']+)' does not depend on any axioms", output)
    unknown = sorted({a.strip() for _, deps in reports for a in deps.split(",")
                      if a.strip() not in {"propext", "Classical.choice", "Quot.sound"}})
    expected = {f"SevenHigh.PackingPilot.{part['module'].removeprefix('SharpPacked')}.{name}"
                for part in manifest["parts"]
                for name in ("consumed", "checked", "excluded")}
    audited = {name for name, _ in reports} | set(free)
    passed = (len(rows) == len(sources) and all(row["exit_status"] == 0 and not row["timed_out"]
              and row["source_unchanged_during_compile"] and not row["forbidden_tokens_outside_comments"] for row in rows)
              and not unknown and audited == expected and len(reports) + len(free) == len(expected))
    receipt = {
        "status": "PASS" if passed else "FAIL", "completed_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": subprocess.check_output(["lean", "--version"], text=True, env=environment).strip(),
        "resource_caps": {"lean_threads": 1, "lean_memory_limit_mib": options.memory_mib,
                          "per_module_wall_timeout_seconds": options.timeout_seconds},
        "resource_measurement": "os.wait4, Linux ru_maxrss in KiB", "commands": rows,
        "axiom_reports": reports, "axiom_free_reports": free, "unapproved_axioms": unknown,
        "packing_manifest_sha256": sha(manifest_path), "driver_sha256": sha(Path(__file__)),
        "aggregation_used": options.aggregate, "original_source_hashes": original_sources,
        "fixture_sha256": manifest["fixture_sha256"], "fixture_nodes": manifest["node_count"],
        "seven_high_source_sha256": sha(base_source), "seven_high_receipt_sha256": sha(base_receipt_path),
        "dependency_olean_sha256": {"SevenHigh": sha(main_build / "SevenHigh.olean"),
                                    "SevenArith": sha(main_build / "SevenArith.olean"),
                                    "FermatCore": sha(fermat_build / "FermatCore.olean"),
                                    "FermatComposite": sha(fermat_build / "FermatComposite.olean")},
        "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "decoder_provenance": {"source_pr": "https://github.com/lefttosolve2/open-math-agents/pull/52334",
                               "source_head": "437342f54bc5f1b4e2771b7175215298c7bbe742",
                               "source_file_sha256": "5b1ce04ed9619bc12388b178d9250fa0cf32e834d97178dde8f86a14cf137270"},
        "scope": "One source-derived fifteen-node conditional subtree exclusion, split into two independently checked closed children and an opaque-child parent. No full exponent-seven certificate or exact catalog target proof.",
        "full_e7_certificate_proved": False, "exact_catalog_target_proved": False,
    }
    (root / "pilot.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
