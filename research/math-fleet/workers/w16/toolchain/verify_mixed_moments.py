#!/usr/bin/env python3
"""Build the frozen mixed-pin dependency and its consumer in one executor.

This runs fresh Lean processes, never the LSP acceptance path. The official
upstream checker is unchanged. These are research helper checks, not an
acceptance claim for the original Erdos77 theorem.
"""

import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


ROOT = Path(__file__).resolve().parent.parent
RESEARCH = ROOT / "research/erdos77"
BUILD = RESEARCH / "build-mixed"
CONFIG = json.loads((ROOT / "toolchain/environment.json").read_text())
PINS_SOURCE = RESEARCH / "MixedPins.Checkpoint3.lean"
PINS_SHA = "10105fadb818e8045836adfe704092355b3ad6b2c7829ebf0cabda6501939e2a"
MOMENTS_SHA = "a6aac5147b4832b2a756cba59b7d4cd6f6bab917bb0fe83a24c84ee770128c4e"
SUPPORT_SOURCE = RESEARCH / "Support.lean"
SUPPORT_SOURCE_SHA = "69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6"
SUPPORT_OLEAN = Path("/tmp/oma-82b69a118bf2-mixed-pins-checkpoint1/Support.olean")
SUPPORT_OLEAN_SHA = "6a638b2f4d42bda6228d3a5f543589cb58c5d51cc440db3437b76a51fa475976"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def resources(pid):
    try:
        proc = Path("/proc") / str(pid)
        stat = (proc / "stat").read_text().split()
        io = dict(line.split(": ", 1) for line in (proc / "io").read_text().splitlines())
        return {
            "state": stat[2],
            "cpu_seconds": (int(stat[13]) + int(stat[14])) / os.sysconf("SC_CLK_TCK"),
            "rss_mib": int(stat[23]) * os.sysconf("SC_PAGE_SIZE") / 2**20,
            "read_mib": int(io["read_bytes"]) / 2**20,
        }
    except (OSError, ValueError, KeyError):
        return None


def run_check(source, module, prefix, expected_audits, dependencies):
    before = sha(source)
    output = BUILD / f"{module}.olean"
    command = [
        str(Path(CONFIG["lean_bin"]) / "lean"), "-j1", "-DwarningAsError=true",
        "--json", f"--root={source.parent}", "-o", str(output), str(source),
    ]
    env = os.environ.copy()
    env["LEAN_PATH"] = str(BUILD) + ":" + CONFIG["direct_lean_path"]
    env.pop("LEAN_SRC_PATH", None)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    begin = time.monotonic()
    process = subprocess.Popen(command, cwd=source.parent, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    samples = []
    timed_out = False
    while True:
        try:
            stdout, stderr = process.communicate(timeout=30)
            break
        except subprocess.TimeoutExpired:
            elapsed = time.monotonic() - begin
            sample = {"seconds": elapsed, "resources": resources(process.pid)}
            samples.append(sample)
            print(json.dumps({"event": "checking", "module": module, **sample}), flush=True)
            if elapsed >= 1200:
                process.kill()
                stdout, stderr = process.communicate()
                timed_out = True
                break
    log = RESEARCH / f"{prefix}.log"
    log.write_text(stdout + stderr)
    diagnostics = [json.loads(line) for line in stdout.splitlines() if line.startswith("{")]
    axioms = {}
    for diagnostic in diagnostics:
        match = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                          diagnostic.get("data", ""), re.S)
        if match:
            axioms[match[1]] = [item.strip() for item in match[2].split(",") if item.strip()]
    receipt = {
        "scope": "Finite mixed Ramsey research helpers, not Erdos77.erdos_77 completion.",
        "command": command, "cwd": str(source.parent), "LEAN_PATH": env["LEAN_PATH"],
        "started_utc": started, "seconds": time.monotonic() - begin,
        "source": str(source), "source_sha256": before,
        "source_unchanged_during_check": sha(source) == before,
        "exit_code": process.returncode, "timed_out": timed_out,
        "stdout": stdout, "stderr": stderr, "log_file": str(log), "log_sha256": sha(log),
        "lean_version": subprocess.run([command[0], "--version"],
                                       capture_output=True, text=True).stdout.strip(),
        "upstream_commit": CONFIG["upstream_commit"], "fc_commit": CONFIG["fc_commit"],
        "mathlib_commit": CONFIG["mathlib_commit"], "axioms": axioms,
        "warning_count": sum(d.get("severity") == "warning" for d in diagnostics),
        "error_count": sum(d.get("severity") == "error" for d in diagnostics),
        "sorry_token_count": len(re.findall(r"\bsorry\b", source.read_text())),
        "admit_token_count": len(re.findall(r"\badmit\b", source.read_text())),
        "dependencies": dependencies, "resource_samples": samples,
    }
    receipt["accepted_helpers"] = (
        process.returncode == 0 and not timed_out and receipt["source_unchanged_during_check"]
        and not receipt["error_count"] and not receipt["warning_count"]
        and not receipt["sorry_token_count"] and not receipt["admit_token_count"]
        and len(axioms) == expected_audits
        and all(set(items) <= ALLOWED_AXIOMS for items in axioms.values())
    )
    if receipt["accepted_helpers"]:
        receipt["olean"] = str(output)
        receipt["olean_sha256"] = sha(output)
    (RESEARCH / f"{prefix}.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"event": "finished", "module": module,
                      **{key: receipt[key] for key in ["exit_code", "seconds", "accepted_helpers",
                                                      "source_sha256", "error_count", "warning_count"]}}),
          flush=True)
    if not receipt["accepted_helpers"]:
        raise RuntimeError(f"{module} did not pass its direct helper check; inspect {log}")
    return receipt


def main():
    assert sha(PINS_SOURCE) == PINS_SHA
    assert sha(RESEARCH / "MixedMoments.lean") == MOMENTS_SHA
    assert sha(SUPPORT_SOURCE) == SUPPORT_SOURCE_SHA
    assert sha(SUPPORT_OLEAN) == SUPPORT_OLEAN_SHA
    BUILD.mkdir(exist_ok=True)
    shutil.copy2(PINS_SOURCE, BUILD / "MixedPins.lean")
    shutil.copy2(SUPPORT_OLEAN, BUILD / "Support.olean")
    support = {"source": str(SUPPORT_SOURCE), "source_sha256": SUPPORT_SOURCE_SHA,
               "olean": str(BUILD / "Support.olean"), "olean_sha256": SUPPORT_OLEAN_SHA,
               "build_receipt": json.loads((RESEARCH / "MixedPins.Support-build.receipt.json").read_text())}
    pins = run_check(BUILD / "MixedPins.lean", "MixedPins", "MixedMoments.MixedPins-build", 9,
                     {"Support": support})
    assert sha(BUILD / "Support.olean") == SUPPORT_OLEAN_SHA
    consumer = run_check(RESEARCH / "MixedMoments.lean", "MixedMoments", "MixedMoments", 8,
                         {"Support": support, "MixedPins": pins})
    assert sha(BUILD / "Support.olean") == SUPPORT_OLEAN_SHA
    assert sha(BUILD / "MixedPins.olean") == pins["olean_sha256"]
    for suffix in [".lean", ".log", ".receipt.json"]:
        shutil.copy2(RESEARCH / ("MixedMoments" + suffix),
                     RESEARCH / ("MixedMoments.Checkpoint1" + suffix))
    print(json.dumps({"event": "frozen", "checkpoint": "MixedMoments.Checkpoint1",
                      "source_sha256": consumer["source_sha256"]}), flush=True)


if __name__ == "__main__":
    main()
