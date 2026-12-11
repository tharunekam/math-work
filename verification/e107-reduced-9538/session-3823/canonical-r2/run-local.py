#!/usr/bin/env python3
"""Coordinated local diagnostic checks; never an official stock verdict.

This driver records commands and raw process observations. Source and objects
are confined to this claimed R2 scope. Caller must coordinate the native lane.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

REPO = Path(__file__).resolve().parents[4]
ROOT = REPO.parent
OUT = Path(__file__).resolve().parent
SDK = ROOT / "runtime/elan/toolchains/leanprover--lean4---v4.33.1"
BASE = ROOT / "runtime/e107-3823/base"
MODULES = {"Ranges": "ReductionR2Ranges", "Diagnostic": "ReductionR2Diagnostic",
           "ChildSmoke": "ReductionR2ChildSmoke"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def fp(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", choices=MODULES)
    parser.add_argument("--memory-mib", type=int, required=True)
    parser.add_argument("--kernel", action="store_true")
    args = parser.parse_args()
    assert 256 <= args.memory_mib <= 8192
    name = MODULES[args.module]
    module = "lemmas.E107SemanticAssembly3823." + name
    rel = Path("lemmas/E107SemanticAssembly3823") / (name + ".lean")
    source = REPO / rel
    object_path = source.with_suffix(".olean")
    attempt = OUT / "local" / (name + "-" + dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))
    attempt.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["PATH"] = str(SDK / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(REPO) + os.pathsep + str(BASE)
    env["LEAN_SRC_PATH"] = env["LEAN_PATH"]
    for key in ["LEAN_SYSROOT", "LEAN_OPTS", "ELAN_TOOLCHAIN"]:
        env.pop(key, None)
    initial = fp(source)
    receipt = {"status": "RUNNING", "started_utc": stamp(), "module": module,
               "source": initial, "memory_limit_mib": args.memory_mib,
               "runner": fp(Path(__file__).resolve()), "commands": [],
               "official_checker_run": False, "registered_problem_solved": False,
               "scope": "Conditional semantic composition/private-support packaging only; all finite case premises remain explicit."}
    write(attempt / "receipt.json", receipt)
    operations = [("compile", [str(SDK / "bin/lean"), "-DwarningAsError=true",
                               "--memory=" + str(args.memory_mib), "--threads=1", "-R", str(REPO),
                               "-o", str(rel.with_suffix(".olean")), str(rel)])]
    if args.kernel:
        operations.append(("kernel", [str(SDK / "bin/leanchecker"), "-v", module]))
    try:
        for phase, argv in operations:
            started = time.monotonic()
            command = {"phase": phase, "argv": argv, "cwd": str(REPO), "started_utc": stamp(),
                       "environment": {k: env[k] for k in ["LEAN_PATH", "LEAN_SRC_PATH"]},
                       "binary": fp(Path(argv[0])), "timeout_seconds": 1800,
                       "memory_policy": "Lean documented --memory limit with one worker; kernel is run only in the coordinated exclusive lane",
                       "lean_memory_limit_mib": args.memory_mib if phase == "compile" else None}
            stdout = attempt / (phase + ".stdout")
            stderr = attempt / (phase + ".stderr")

            with stdout.open("wb") as out, stderr.open("wb") as err:
                child = subprocess.Popen(argv, cwd=REPO, env=env, stdout=out, stderr=err,
                                         start_new_session=True)
                terminated = None
                while True:
                    ended, status, usage = os.wait4(child.pid, os.WNOHANG)
                    if ended:
                        child.returncode = os.waitstatus_to_exitcode(status)
                        break
                    if time.monotonic() - started > 1800 and terminated is None:
                        os.killpg(child.pid, signal.SIGTERM)
                        terminated = time.monotonic()
                    elif terminated is not None and time.monotonic() - terminated > 5:
                        os.killpg(child.pid, signal.SIGKILL)
                    time.sleep(0.05)
            command.update(exit=child.returncode, elapsed_seconds=time.monotonic() - started,
                           finished_utc=stamp(), stdout=fp(stdout), stderr=fp(stderr),
                           timed_out=terminated is not None,
                           resources={"observer": "os.wait4", "max_rss_kib": usage.ru_maxrss,
                                      "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
                                      "minor_page_faults": usage.ru_minflt, "major_page_faults": usage.ru_majflt})
            write(attempt / (phase + ".json"), command)
            receipt["commands"].append(command)
            write(attempt / "receipt.json", receipt)
            print(json.dumps({"phase": phase, "exit": child.returncode,
                              "seconds": command["elapsed_seconds"], "rss_kib": usage.ru_maxrss}), flush=True)
            assert child.returncode == 0 and terminated is None
            text = stdout.read_text() + stderr.read_text()
            assert re.search(r"(^|\n).*\b(?:error|warning):", text) is None
            assert fp(source) == initial
            if phase == "compile":
                declared = re.findall(r"^#print axioms (.+)$", source.read_text(), re.M)
                found = {}
                axiom_pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
                axiom_text = stdout.read_text()
                assert not axiom_pattern.sub("", axiom_text).strip(), axiom_text
                for match in axiom_pattern.finditer(axiom_text):
                    name_, values = match.groups()
                    axioms = [] if values is None else [x.strip() for x in values.split(",") if x.strip()]
                    assert name_ not in found and set(axioms) <= ALLOWED
                    found[name_] = axioms
                assert len(found) == len(declared)
                assert all(any(full == short or full.endswith("." + short) for full in found) for short in declared)
                receipt["named_axioms"] = found
                receipt["object"] = fp(object_path)
            else:
                assert stdout.read_text() == "replaying " + module + "\n"
                assert fp(object_path) == receipt["object"]
        receipt.update(status="PASS", finished_utc=stamp())
    except Exception as exc:
        receipt.update(status="FAIL", failure=repr(exc), finished_utc=stamp())
        write(attempt / "receipt.json", receipt)
        raise
    write(attempt / "receipt.json", receipt)
    print(json.dumps({"receipt": str(attempt / "receipt.json"), "status": receipt["status"]}), flush=True)


if __name__ == "__main__":
    main()
