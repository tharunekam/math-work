import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


workspace = Path(os.environ["GITHUB_WORKSPACE"])
packet = workspace / "evidence" / os.environ["PACKET"]
official = workspace / "official"
formal = workspace / "formal"
out = workspace / "results"
out.mkdir(exist_ok=True)
proof = "proofs/oeis-a354457.lean"
statement = "statements/oeis-a354457.lean"
module = "OMAStatements.S_oeis_a354457"
report = {
    "worker_commit": os.environ["GITHUB_SHA"],
    "upstream_commit": os.environ["UPSTREAM"],
    "formal_conjectures": os.environ["FORMAL"],
    "mathlib": os.environ["MATHLIB"],
    "lean_commit": os.environ["LEAN_COMMIT"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "commands": [],
    "source_sha256": {},
    "accepted": False,
}


def save():
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def run(label, cwd, *args):
    result = subprocess.run(args, cwd=cwd, capture_output=True)
    (out / (label + ".stdout")).write_bytes(result.stdout)
    (out / (label + ".stderr")).write_bytes(result.stderr)
    report["commands"].append({
        "name": label, "cwd": str(cwd), "argv": list(args),
        "exit": result.returncode, "stdout": label + ".stdout", "stderr": label + ".stderr",
    })
    save()
    sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    result.check_returncode()
    return result.stdout.decode()


def fingerprint(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    proof_digest = "106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d"
    statement_digest = "20d3c4e0094115fa1378d4fe3a53f1cad6cd56c2e050b3536f07df0da158efca"
    for path, expected in [(proof, proof_digest), (statement, statement_digest)]:
        actual = fingerprint(official / path)
        if actual != expected:
            raise ValueError("Pinned source mismatch: " + path)
        report["source_sha256"][path] = actual
    version = run("lean-version", formal, "lean", "--version").strip()
    if report["lean_commit"] not in version:
        raise ValueError("Unexpected compiler: " + version)
    report["lean_version"] = version
    run("lint", official, "python3", "-I", "tools/lint.py", proof, "data/catalog.json")
    verdict_path = out / "root-verdict.json"
    run("official-root-check", official, "bash", "tools/check.sh", proof, str(verdict_path))
    verdict = json.loads(verdict_path.read_text())
    fields = {"ok": True, "errors": [], "verdict": "accepted", "file": proof,
              "target": "type_of% @OMA.S_oeis_a354457.main", "theorem": "OMA.solution",
              "prerequisite": statement, "imports": module, "polarity": "proof"}
    if any(verdict.get(key) != value for key, value in fields.items()):
        raise ValueError("The root verdict did not certify the registered theorem")

    lib = formal / ".lake/build/lib/lean"
    lib.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(official / proof, formal / "AcceptedA354457.lean")
    run("accepted-module", formal, "lake", "env", "lean", "-DautoImplicit=false",
        "-o", str(lib / "AcceptedA354457.olean"), "AcceptedA354457.lean")
    for name in ["SquareWitness", "Minima", "Review"]:
        filename = name + ".lean"
        src = packet / filename
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", src.read_text()):
            raise ValueError("Unapproved declaration or placeholder in " + filename)
        report["source_sha256"][filename] = fingerprint(src)
        shutil.copyfile(src, formal / filename)
        run(name, formal, "lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
            "-o", str(lib / (name + ".olean")), filename)

    text = (out / "Review.stdout").read_text()
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    declarations = [
        "A354457Attainment.factorial_square_witness",
        "W68.A354457.commonMinimum_attained",
        "W68.A354457.squareMinimum_attained",
        "A354457Attainment.source_minima",
        "A354457Attainment.least_square_product",
        "A354457Attainment.original_sqrt_formula",
    ]
    reports = {}
    for declaration in declarations:
        prefix = re.escape("'" + declaration + "'")
        pattern = prefix + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, text))
        if len(matches) != 1:
            raise ValueError("Missing or duplicate kernel axiom report for " + declaration)
        axioms = {s.strip() for s in (matches[0].group(1) or "").split(",") if s.strip()}
        if not axioms <= allowed:
            raise ValueError(f"Unapproved axioms in {declaration}: {sorted(axioms - allowed)}")
        reports[declaration] = sorted(axioms)
    report["axioms"] = reports
    report["accepted"] = True
    save()


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        report["error"] = str(exc)
        save()
        raise
