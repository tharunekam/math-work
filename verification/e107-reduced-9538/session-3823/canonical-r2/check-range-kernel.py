#!/usr/bin/env python3
"""Replay the already strict-compiled original-module range composition.

This does not recompile the source. The reconciled compiler receipt and exact
source/object bytes are checked before and after the independent replay.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

OUT = Path(__file__).resolve().parent
REPO = OUT.parents[3]
ROOT = REPO.parent
SDK = ROOT / "runtime/elan/toolchains/leanprover--lean4---v4.33.1"
BASE = ROOT / "runtime/e107-3823/base"
MODULE = "lemmas.E107SemanticAssembly3823.ReductionR2Ranges"
PRIOR = OUT / "local/ReductionR2Ranges-20261211T211956312682Z/reconciled-compile.json"
PRIOR_HASH = "355c20130bfac40ddbb074c0daec8d818ba983f99fef1f3cd72db34d09949a4d"


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def fp(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    assert fp(PRIOR)["sha256"] == PRIOR_HASH
    prior = json.loads(PRIOR.read_text())
    source = Path(prior["source"]["path"])
    object_path = Path(prior["object"]["path"])
    assert source == REPO / "lemmas/E107SemanticAssembly3823/ReductionR2Ranges.lean"
    assert object_path == source.with_suffix(".olean")
    assert fp(source) == prior["source"] and fp(object_path) == prior["object"]
    attempt = OUT / "local" / ("ReductionR2Ranges-kernel-" + dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ"))
    attempt.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["PATH"] = str(SDK / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(REPO) + os.pathsep + str(BASE)
    env["LEAN_SRC_PATH"] = env["LEAN_PATH"]
    for name in ["LEAN_SYSROOT", "LEAN_OPTS", "ELAN_TOOLCHAIN"]:
        env.pop(name, None)
    argv = [str(SDK / "bin/leanchecker"), "-v", MODULE]
    receipt = {"status": "RUNNING", "module": MODULE, "started_utc": now(),
               "prior_strict_compile": fp(PRIOR), "source": prior["source"], "object": prior["object"],
               "runner": fp(Path(__file__).resolve()), "command": argv,
               "checker_binary": fp(Path(argv[0])), "cwd": str(REPO),
               "environment": {k: env[k] for k in ["LEAN_PATH", "LEAN_SRC_PATH"]},
               "official_checker_run": False, "registered_problem_solved": False,
               "timeout_seconds": 1800}
    record = attempt / "receipt.json"
    record.write_text(json.dumps(receipt, indent=2) + "\n")
    stdout = attempt / "kernel.stdout"
    stderr = attempt / "kernel.stderr"
    start = time.monotonic()
    killed = None
    with stdout.open("wb") as out, stderr.open("wb") as err:
        child = subprocess.Popen(argv, cwd=REPO, env=env, stdout=out, stderr=err, start_new_session=True)
        while True:
            ended, status, usage = os.wait4(child.pid, os.WNOHANG)
            if ended:
                child.returncode = os.waitstatus_to_exitcode(status)
                break
            if time.monotonic() - start > 1800 and killed is None:
                os.killpg(child.pid, signal.SIGTERM)
                killed = time.monotonic()
            elif killed is not None and time.monotonic() - killed > 5:
                os.killpg(child.pid, signal.SIGKILL)
            time.sleep(0.05)
    passed = (child.returncode == 0 and killed is None and not stderr.read_bytes()
              and stdout.read_text() == "replaying " + MODULE + "\n"
              and fp(source) == prior["source"] and fp(object_path) == prior["object"])
    receipt.update(status="PASS" if passed else "FAIL", exit=child.returncode,
                   timed_out=killed is not None, elapsed_seconds=time.monotonic() - start,
                   finished_utc=now(), stdout=fp(stdout), stderr=fp(stderr),
                   resources={"observer": "os.wait4", "max_rss_kib": usage.ru_maxrss,
                              "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
                              "minor_page_faults": usage.ru_minflt, "major_page_faults": usage.ru_majflt})
    record.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "receipt": fp(record),
                      "elapsed_seconds": receipt["elapsed_seconds"], "rss_kib": usage.ru_maxrss}), flush=True)
    assert passed


if __name__ == "__main__":
    main()
