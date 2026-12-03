"""Compile only the new conditional size-35 helpers under the owned runtime locks.

This never invokes the size-32 certificate replay or a SAT solver.  Timeout runs
inside the existing sandbox so its runtime parent retains both locks until the
Lean child has actually stopped.  Research modules are not a root submission.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    audit = Path(__file__).resolve().parent
    session = audit.parents[1]
    runtime = session / "runtime"
    formal = runtime / "formal"
    build = audit / "build"
    logs = audit / "verification"
    (build / "OMAStatements").mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    manifest = json.loads((formal / "lake-manifest.json").read_text())
    paths = [build, formal / ".lake/build/lib/lean"]
    paths += [formal / ".lake/packages" / p["name"] / ".lake/build/lib/lean"
              for p in manifest["packages"]]
    lean = "/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/lean"
    modules = [
        ("OMAStatements.S_oeis_a214294", audit / "source/lean"),
        *[(name, audit / "derived") for name in
          ["Geometry35", "Sinz35", "Encoding35", "Rup35", "CertificateBridge35"]],
    ]
    receipt = {
        "scope": "Conditional research helpers only; no size-35 UNSAT certificate supplied",
        "expected_lean_version": "4.33.1",
        "threads": 1,
        "runtime_wrapper": str(runtime / "run"),
        "seconds_per_module": args.seconds,
        "modules": [],
        "all_compiled": False,
    }
    for module, source_root in modules:
        rel = Path(*module.split("."))
        source = source_root / rel.with_suffix(".lean")
        output = build / rel.with_suffix(".olean")
        log = logs / (module + ".log")
        cmd = [str(runtime / "run"), "env", "LEAN_PATH=" + ":".join(map(str, paths)),
               "timeout", "--signal=TERM", "--kill-after=5s", str(args.seconds) + "s",
               lean, "-j1", "-o", str(output), str(rel.with_suffix(".lean"))]
        print("Compiling " + module, flush=True)
        start = time.monotonic()
        with log.open("w") as stream:
            completed = subprocess.run(cmd, cwd=source_root, stdout=stream,
                                       stderr=subprocess.STDOUT)
        row = {"module": module, "source_sha256": sha(source),
               "exit": completed.returncode, "elapsed_seconds": time.monotonic() - start,
               "log": str(log), "command": cmd}
        if completed.returncode == 0:
            row["olean_sha256"] = sha(output)
        receipt["modules"].append(row)
        (logs / "helper-build.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(row), flush=True)
        if completed.returncode:
            print(log.read_text(), flush=True)
            raise SystemExit(completed.returncode)
    receipt["all_compiled"] = True
    (logs / "helper-build.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
