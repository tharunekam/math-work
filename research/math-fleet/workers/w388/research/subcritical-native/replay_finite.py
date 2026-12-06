"""Replay the three finite W388 modules from an immutable Git tree."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from datetime import datetime, timezone

MODULES = {
    "ErasedRowsCore": ("WheelErasedRows", ("reserve_assignment", "uniform_repair")),
    "QuarterDimension": ("WheelQuarterDimension", ("shell_loss", "dyadic_loss", "count_deletions", "quarter_support_survivors")),
    "RichardsInterval": ("WheelRichards", ("prime_three_divisor", "row_of_factor", "richards_interval")),
}
ROOT = "research/math-fleet/workers/w388/research/subcritical-native"
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
def sha256(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("commit")
    parser.add_argument("lean", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if PIN not in version:
        raise ValueError("unexpected Lean release " + version)
    records = {}
    for module, (namespace, declarations) in MODULES.items():
        filename = module + ".lean"
        path = args.commit + ":" + ROOT + "/" + filename
        src = subprocess.check_output(["git", "-C", args.repository, "show", path])
        oid = subprocess.check_output(["git", "-C", args.repository, "rev-parse", path], text=True).strip()
        (args.output / filename).write_bytes(src)
        argv = [str(args.lean), "-j1", "-DwarningAsError=true", "--json", "-o", module + ".olean", filename]
        job = subprocess.run(argv, cwd=args.output, capture_output=True)
        (args.output / (module + ".stdout")).write_bytes(job.stdout)
        (args.output / (module + ".stderr")).write_bytes(job.stderr)
        if job.returncode or job.stderr:
            raise RuntimeError(f"{module}: exit {job.returncode}, see captured output")
        audits = {}
        for line in job.stdout.splitlines():
            diag = json.loads(line)
            if diag["severity"] != "information":
                raise ValueError(diag)
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", diag["data"])
            if not m or m[1] in audits:
                raise ValueError(diag)
            ax = {s for s in (m[2] or "").split(", ") if s}
            if not ax <= ALLOWED:
                raise ValueError((m[1], ax))
            audits[m[1]] = sorted(ax)
        if set(audits) != {namespace + "." + name for name in declarations}:
            raise ValueError(audits)
        records[module] = {"argv": argv, "exit": job.returncode, "source_git_blob": oid,
                           "source_sha256": sha256(src), "stdout_sha256": sha256(job.stdout),
                           "stderr_sha256": sha256(job.stderr),
                           "olean_sha256": sha256((args.output / (module + ".olean")).read_bytes()),
                           "axioms": audits}
    result = {"status": "ACCEPTED", "source_git_commit": args.commit, "lean": version,
              "timestamp": datetime.now(timezone.utc).isoformat(), "modules": records,
              "environment": {key: os.environ.get(key) for key in ("LEAN_PATH", "LD_LIBRARY_PATH", "LD_PRELOAD")}}
    (args.output / "accepted.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: len(v["axioms"]) for k, v in records.items()}))

if __name__ == "__main__":
    main()
