"""Replay the accepted A263190 existence proof and check uniqueness against the same definition."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


workspace = Path(os.environ["GITHUB_WORKSPACE"])
official = workspace / "official"
formal = workspace / "formal"
packet = workspace / "evidence" / os.environ["PACKET"]
out = workspace / "results"
out.mkdir(exist_ok=True)
child = "proofs/oeis-a263190.R1.H1.lean"
reduction = "reductions/oeis-a263190.R1.lean"
statement = "statements/oeis-a263190.lean"
pins = {
    child: "125757f5630869328ae36ed1ba41b7a871543596e9ec885d1f44399d89a5f3c7",
    reduction: "037f7777555786018530003acb45a7e6d075208d78cf2fc368c8881b682c9855",
    statement: "eec1296d968e54b08bff2127b1558f13e3ba7b42b8355985bb2c8e8c7c4bbe47",
}
report = {
    "worker_commit": os.environ["GITHUB_SHA"], "upstream_commit": os.environ["UPSTREAM"],
    "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
    "lean_commit": os.environ["LEAN_COMMIT"], "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "commands": [], "sources": {}, "accepted": False,
}


def save():
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def record(label, cwd, *command):
    process = subprocess.run(command, cwd=cwd, capture_output=True)
    for stream, data in [("stdout", process.stdout), ("stderr", process.stderr)]:
        (out / f"{label}.{stream}").write_bytes(data)
    report["commands"].append({"name": label, "command": list(command), "cwd": str(cwd),
                               "exit": process.returncode, "stdout": f"{label}.stdout", "stderr": f"{label}.stderr"})
    save()
    sys.stdout.buffer.write(process.stdout)
    sys.stderr.buffer.write(process.stderr)
    process.check_returncode()
    return process.stdout.decode()


def fingerprint(data):
    header = f"blob {len(data)}\0".encode()
    return {"git_blob": hashlib.sha1(header + data).hexdigest(), "sha256": hashlib.sha256(data).hexdigest()}


def main():
    for path, expected in pins.items():
        digest = fingerprint((official / path).read_bytes())
        if digest["sha256"] != expected:
            raise ValueError("Canonical input mismatch: " + path)
        report["sources"][path] = digest
    report["lean_version"] = record("version", formal, "lean", "--version").strip()
    if report["lean_commit"] not in report["lean_version"]:
        raise ValueError("Compiler differs from the registered toolchain")
    record("lint", official, "python3", "-I", "tools/lint.py", child, "data/catalog.json")
    verdict_file = out / "existence-verdict.json"
    record("official-check", official, "bash", "tools/check.sh", child, str(verdict_file))
    verdict = json.loads(verdict_file.read_text())
    expected = {"file": child, "type": "step", "ok": True, "verdict": "accepted", "errors": [],
                "theorem": "OMA.solution", "target": "OMA.R_oeis_a263190_R1.H1", "prerequisite": reduction,
                "polarity": "proof", "imports": "OMAReductions.R_oeis_a263190_R1"}
    if any(verdict.get(key) != value for key, value in expected.items()):
        raise ValueError("The official verdict does not certify the registered existence child")

    library = formal / ".lake/build/lib/lean"
    library.mkdir(parents=True, exist_ok=True)
    for name, src in [("AcceptedA263190Existence", official / child),
                      ("Unique", packet / "Unique.lean"), ("Review", packet / "Review.lean")]:
        data = src.read_bytes()
        flags = ["-DautoImplicit=false"]
        if name != "AcceptedA263190Existence":
            if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", data):
                raise ValueError("Unapproved keyword in " + src.name)
            report["sources"][src.name] = fingerprint(data)
            flags.append("-DwarningAsError=true")
        shutil.copyfile(src, formal / (name + ".lean"))
        record(name, formal, "lake", "env", "lean", *flags, "-o", str(library / (name + ".olean")), name + ".lean")

    output = (out / "Review.stdout").read_text()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    report["axioms"] = {}
    for name in ("A263190Fidelity.unique", "A263190Fidelity.existsUnique", "A263190Fidelity.existsUnique_diagonal"):
        pattern = re.escape("'" + name + "'") + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, output))
        if len(matches) != 1:
            raise ValueError("Missing or duplicate kernel report for " + name)
        axioms = {x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()}
        if not axioms <= allowed:
            raise ValueError(f"Unapproved axioms in {name}: {sorted(axioms - allowed)}")
        report["axioms"][name] = sorted(axioms)
    report["accepted"] = True
    save()


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        report["error"] = str(exc)
        save()
        raise
