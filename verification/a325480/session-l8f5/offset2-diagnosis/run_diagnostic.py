"""Run exact offset2 diagnostics using only an authenticated failed-run prefix.

Diagnostic results never constitute acceptance of an original Result, seed,
or registered theorem. The uncaught compiler exception is retained verbatim.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "followon"))
from evidence import need, sha, write_json, runtime, sidecars

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KERNEL = "Owner36Offset2KernelDiagnosticL8f5"
EVAL = "Owner36Offset2EvalDiagnosticL8f5"
CLAIM = "A325480Modular.AnchorCertificate.Offset2KernelDiagnosticL8f5.offset2Decision"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("request", type=Path)
    cli.add_argument("--formal", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    req = json.loads(args.request.read_bytes())
    seed_request = json.loads((BASE / "request.json").read_bytes())
    output = args.output.resolve()
    build, raw = output / "build", output / "diagnostic-raw"
    raw.mkdir(parents=True, exist_ok=True)
    certificate_path = output / "partial3-reuse-certificate.json"
    need(certificate_path.is_file(), "Missing separately typed third-run prefix certificate")
    certificate = json.loads(certificate_path.read_bytes())
    need(certificate["schema"] == "a325480-authenticated-failed-prefix-v2"
         and certificate["prefix_authenticated"] is True
         and certificate["source_run_complete"] is False
         and certificate["source_run_conclusion"] == "failure"
         and certificate["complete_seed"] is False and certificate["official_checked"] is False
         and certificate["excluded_failed_module"] == "Owner36Adaptive25G00Result"
         and certificate["origin"]["run_id"] == 48901493495,
         "Partial cache must retain its exact failed, incomplete scope")
    rt, external, lean, checker = runtime(args.formal, seed_request)
    checkout = Path(subprocess.check_output(["git", "-C", str(BASE), "rev-parse", "--show-toplevel"], text=True).strip())
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    need(head == os.environ.get("GITHUB_SHA"), "Diagnostic code is not the hosted checkout")
    expected = {r["module"] for r in seed_request["dependencies"]} | {"Owner36Adaptive25G00Data"}
    need(len(expected) == 14 and set(certificate["copied_modules"]) == expected,
         "Wrong completed module inventory")
    need(certificate["request_sha256"] == sha(BASE / "request.json") and certificate["fresh_runtime"] == rt,
         "Prefix source request or runtime changed")
    need(certificate["driver_checkout_commit"] == head, "Prefix authentication belongs to another checkout")
    need(req["original_failure_run"] == 48901493495 and req["seed"] == 25 and req["offset"] == 2,
         "Wrong diagnostic source failure or proposition")
    need(int(req["code_hex"], 16) == int(req["code_decimal"]) and int(req["code_hex"], 16).bit_length() == 933,
         "Diagnostic certificate word differs")
    for module, wanted in req["exact_import_sources"].items():
        need(sha(build / (module + ".lean")) == wanted, "Exact diagnostic dependency changed")
    env = dict(os.environ)
    paths = [build] + external
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths)
    summary = {
        "session": req["session"], "github_sha": head,
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "driver_sha256": sha(Path(__file__)), "request_sha256": sha(args.request),
        "prefix_certificate_sha256": sha(certificate_path), "runtime": rt,
        "official_checked": False, "original_result_accepted": False,
        "seed25_accepted": False, "registered_H2_proved": False,
        "kernel_diagnostic_passed": False, "eval_result": None, "records": {},
    }
    write_json(output / "diagnostic-summary.json", summary)

    def resolve_object(module):
        relative = Path(module.replace(".", "/") + ".olean")
        obj = next((p / relative for p in paths if (p / relative).is_file()), None)
        need(obj is not None, "Missing real imported object: " + module)
        return obj

    for module in [KERNEL, EVAL]:
        origin = args.request.resolve().parent / (module + ".lean")
        need(sha(origin) == req["sources"][origin.name], "Unreviewed diagnostic source")
        tracked = subprocess.check_output(["git", "-C", str(checkout), "show", "HEAD:" + str(origin.relative_to(checkout))])
        need(tracked == origin.read_bytes(), "Working diagnostic differs from committed bytes")
        source = build / origin.name
        shutil.copyfile(origin, source)
        imports = re.findall(r"^(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", source.read_text(), re.M)
        direct = {dep: {"olean_sha256": sha(resolve_object(dep)), "sidecars": sidecars(resolve_object(dep))}
                  for dep in imports}
        record = {"module": module, "source_sha256": sha(source), "runtime": rt,
                  "direct_imports": direct, "stages": [], "complete": False}
        obj = source.with_suffix(".olean")

        def command(label, argv):
            stdout, stderr = raw / (module + "." + label + ".stdout"), raw / (module + "." + label + ".stderr")
            resources = raw / (module + "." + label + ".resources")
            executed = ["/usr/bin/time", "-v", "-o", str(resources), "timeout", "--kill-after=30s", "1800s", *argv]
            start, stamp = time.monotonic(), datetime.now(timezone.utc).isoformat()
            with stdout.open("wb") as out, stderr.open("wb") as err:
                proc = subprocess.run(executed, cwd=build, env=env, stdout=out, stderr=err)
                code = proc.returncode
            row = {"stage": label, "argv": argv, "executed_argv": executed, "cwd": str(build), "utc": stamp,
                   "seconds": round(time.monotonic()-start, 3), "exit_code": code,
                   "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr), "resources_sha256": sha(resources)}
            record["stages"].append(row)
            write_json(raw / (module + ".json"), record)
            print(module, label, code, row["seconds"], flush=True)
            print(stdout.read_text(errors="replace")[-6000:], flush=True)
            print(stderr.read_text(errors="replace")[-6000:], flush=True)
            return code, stdout.read_text(errors="replace"), stderr.read_text(errors="replace")

        code, out, err = command("compiler", [lean, "--root=.", "-j1", "-M24000", "-DElab.async=false",
                                             "-DwarningAsError=true", "-o", obj.name, source.name])
        if code == 0 and module == KERNEL:
            need(not err.strip() and "sorryAx" not in out, "Unexpected compiler diagnostics or admission")
            reports = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
            need([n for n, _ in reports] == [CLAIM], "Wrong diagnostic axiom report")
            axes = [a.strip() for a in reports[0][1].split(",") if a.strip()]
            need(set(axes) <= ALLOWED, "Unapproved diagnostic axiom")
            kernel_code, kernel_out, kernel_err = command("kernel", [checker, "-v", module])
            if kernel_code == 0:
                need((kernel_out + kernel_err).strip() == "replaying " + module,
                     "Unexpected independent kernel output")
                record.update(complete=True, objects=sidecars(obj), axioms=axes)
                summary["kernel_diagnostic_passed"] = True
        elif code == 0 and module == EVAL:
            need(not err.strip() and out.strip() in {"true", "false"}, "Unexpected evaluation output")
            record.update(complete=True, objects=sidecars(obj), computation_only=True)
            summary["eval_result"] = out.strip() == "true"
        write_json(raw / (module + ".json"), record)
        summary["records"][module] = record
        write_json(output / "diagnostic-summary.json", summary)
    # A failed theorem diagnostic fails this job, even when #eval returns true.
    return 0 if summary["kernel_diagnostic_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
