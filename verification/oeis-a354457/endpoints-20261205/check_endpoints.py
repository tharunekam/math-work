"""Verify the boundary declarations against the previously checked A354457 definitions."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
out = workspace / "results"
formal = workspace / "formal"
prior = workspace / "evidence" / os.environ["PACKET"]
packet = workspace / "evidence" / os.environ["ENDPOINT_PACKET"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
declarations = ["a_zero", "b_zero", "a_one", "b_one", "eq_iff_ne_one"]
report = {
    "accepted": False,
    "worker_commit": os.environ["GITHUB_SHA"],
    "upstream_commit": os.environ["UPSTREAM"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "commands": [],
    "source_sha256": {},
    "axioms": {},
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save():
    (out / "endpoint-receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def verify():
    recorded = json.loads((out / "receipt.json").read_text())
    if not recorded["accepted"] or recorded["worker_commit"] != report["worker_commit"]:
        raise ValueError("Missing fresh certificate for the imported minima")
    baseline = json.loads((prior / "validated-receipt.json").read_text())["report"]
    for name in ["SquareWitness.lean", "Minima.lean", "Review.lean"]:
        if digest(prior / name) != baseline["source_sha256"][name]:
            raise ValueError("Imported source differs from the merged checker receipt: " + name)
    report["prior_receipt_sha256"] = digest(out / "receipt.json")
    review = ""
    for module in ["Endpoints", "CheckEndpoints"]:
        filename = module + ".lean"
        source = packet / filename
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source.read_text()):
            raise ValueError("Unapproved keyword in " + filename)
        report["source_sha256"][filename] = digest(source)
        shutil.copyfile(source, formal / filename)
        argv = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", str(formal / ".lake/build/lib/lean" / (module + ".olean")), filename]
        result = subprocess.run(argv, cwd=formal, capture_output=True)
        for stream in ["stdout", "stderr"]:
            (out / (module + "." + stream)).write_bytes(getattr(result, stream))
        report["commands"].append({"name": module, "argv": argv, "cwd": str(formal),
                                   "exit": result.returncode, "stdout": module + ".stdout",
                                   "stderr": module + ".stderr"})
        save()
        sys.stdout.buffer.write(result.stdout)
        sys.stderr.buffer.write(result.stderr)
        result.check_returncode()
        review = result.stdout.decode()
    for suffix in declarations:
        name = "A354457Endpoints." + suffix
        pattern = re.escape("'" + name + "'") + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, review))
        if len(matches) != 1:
            raise ValueError("Missing or ambiguous kernel audit for " + name)
        axioms = {s.strip() for s in (matches[0].group(1) or "").split(",") if s.strip()}
        if not axioms <= allowed:
            raise ValueError("Unapproved axioms for " + name)
        report["axioms"][name] = sorted(axioms)
    report["accepted"] = True
    save()


if __name__ == "__main__":
    try:
        verify()
    except Exception as error:
        report["error"] = str(error)
        save()
        raise
