#!/usr/bin/env python3
"""One source-identical diagnostic compile with the exact stock implicit flags.

The canonical import and official guard remain a separate hosted stock gate.
This writes a new object and does not replace prior verified source or objects.
"""
from __future__ import annotations
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

OUT = Path(__file__).resolve().parent
REPO = OUT.parents[4]
ROOT = REPO.parent
SDK = ROOT / "runtime/elan/toolchains/leanprover--lean4---v4.33.1"
BASE = ROOT / "runtime/e107-3823/base"
SOURCE = REPO / "lemmas/E107SemanticAssembly3823/ReductionR2Diagnostic.lean"
SOURCE_SHA256 = "7f3a8f8a26e66e168160ec3579b332c838f9b160da0424f06fc9091e81820178"
PARENT = REPO / "lemmas/E107SemanticAssembly3823/SemanticRegisteredH2.lean"
NAMESPACE = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def fp(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    record_path = OUT / "receipt.json"
    object_path = OUT / "ReductionR2Diagnostic.stock-flags.olean"
    assert not record_path.exists() and not object_path.exists()
    source = fp(SOURCE)
    assert source["sha256"] == SOURCE_SHA256
    old_object = fp(SOURCE.with_suffix(".olean"))
    imports = {"source": fp(PARENT), "object": fp(PARENT.with_suffix(".olean"))}
    argv = [str(SDK / "bin/lean"), "-DwarningAsError=true",
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "--memory=6144", "--threads=1", "-R", str(REPO),
            "-o", str(object_path), str(SOURCE.relative_to(REPO))]
    env = os.environ.copy()
    env["PATH"] = str(SDK / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(REPO) + os.pathsep + str(BASE)
    env["LEAN_SRC_PATH"] = env["LEAN_PATH"]
    for key in ["LEAN_SYSROOT", "LEAN_OPTS", "ELAN_TOOLCHAIN"]:
        env.pop(key, None)
    receipt = {"status": "RUNNING", "started_utc": now(), "source": source,
               "prior_object_preserved": old_object, "literal_parent_import": imports,
               "compiler": fp(SDK / "bin/lean"), "runner": fp(Path(__file__).resolve()),
               "command": argv, "cwd": str(REPO), "timeout_seconds": 1800,
               "environment": {k: env[k] for k in ["LEAN_PATH", "LEAN_SRC_PATH"]},
               "official_checker_run": False, "independent_kernel_rerun": False,
               "registered_problem_solved": False,
               "scope": "Same flattened diagnostic source; test exact stock reduction implicit-elaboration flags. Canonical imports and statement guard remain separate."}
    record_path.write_text(json.dumps(receipt, indent=2) + "\n")
    stdout = OUT / "compile.stdout"
    stderr = OUT / "compile.stderr"
    start = time.monotonic()
    killed = None
    with stdout.open("xb") as out, stderr.open("xb") as err:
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
    receipt.update(exit=child.returncode, timed_out=killed is not None,
                   elapsed_seconds=time.monotonic() - start, finished_utc=now(),
                   stdout=fp(stdout), stderr=fp(stderr),
                   resources={"observer": "os.wait4", "max_rss_kib": usage.ru_maxrss,
                              "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
                              "minor_page_faults": usage.ru_minflt, "major_page_faults": usage.ru_majflt})
    try:
        assert child.returncode == 0 and killed is None and not stderr.read_bytes()
        pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
        text = stdout.read_text()
        assert not pattern.sub("", text).strip(), text
        reports = {}
        for match in pattern.finditer(text):
            name, raw = match.groups()
            assert name not in reports
            reports[name] = [] if raw is None else [x.strip() for x in raw.split(",") if x.strip()]
            assert set(reports[name]) <= {"propext", "Classical.choice", "Quot.sound"}
        assert set(reports) == {NAMESPACE + "." + n for n in
            ["trace_start", "trace_extend", "trace_finalize", "all_refuted_of_ranges", "main"]}
        assert fp(SOURCE) == source and fp(SOURCE.with_suffix(".olean")) == old_object
        assert {"source": fp(PARENT), "object": fp(PARENT.with_suffix(".olean"))} == imports
        receipt.update(status="PASS", object=fp(object_path), named_axioms=reports)
    except Exception as exc:
        receipt.update(status="FAIL", failure=repr(exc))
    record_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "receipt": fp(record_path),
                      "exit": child.returncode, "seconds": receipt["elapsed_seconds"],
                      "rss_kib": usage.ru_maxrss}), flush=True)
    assert receipt["status"] == "PASS"


if __name__ == "__main__":
    main()
