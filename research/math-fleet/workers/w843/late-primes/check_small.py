"""Compile the pure finite witnesses with the official standard library."""

from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys


def main():
    worker = Path(sys.argv[1]).resolve()
    dest = Path("checked").resolve()
    dest.mkdir(exist_ok=True)
    report = Path("out").resolve()
    report.mkdir(exist_ok=True)
    kit = worker / "finite-next"
    subprocess.run([sys.executable, "-I", str(kit / "export.py"), str(kit / "certificate67.json"),
                    str(kit / "verified67.json"), str(dest)], check=True)
    for path in (worker / "late-primes/FourSiteObstruction.lean", worker / "exact61/IntegerWitness61.lean", worker / "late-primes/Fractional83.lean"):
        shutil.copyfile(path, dest / path.name)
    modules = [
        ("IntegerWitness61", "Exact61", ["integer_cover_131"]),
        ("Fractional83", "Fractional83", ["residues_valid","prime_budget","every_site"]),
        ("FourSiteObstruction", "Obstruction", ["uncovered_in_four", "all_deletions_covered", "individual_pairs"]),
        ("WeightedCover", "Weighted", ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"]),
        ("Spec67", "Exact67", []),
        ("Witness67", "Exact67", ["integer_cover", "translated_residues", "period_eq_prime_product", "consecutive_units"]),
    ]
    env = os.environ | {"LEAN_PATH": str(dest)}
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    assert "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6," in version
    records = []
    for name, namespace, theorems in modules:
        source = dest / (name + ".lean")
        blob = source.read_bytes()
        assert not re.search(rb"\b(sorry|admit|axiom|native_decide|sorryAx)\b", blob)
        args = ["lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        r = subprocess.run(args, cwd=dest, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = r.stdout.decode()
        (report / (name + ".log")).write_text(log)
        shutil.copyfile(source, report / source.name)
        record = {"name": name, "command": args, "source_sha256": sha256(blob).hexdigest(),
                  "exit": r.returncode, "axioms": {}, "verified": False}
        if not r.returncode and "sorryAx" not in log and "uses 'sorry'" not in log:
            for theorem in theorems:
                q = f"Fleet687.{namespace}.{theorem}"
                pattern = "'" + re.escape(q) + r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])"
                hits = re.findall(pattern, log)
                if len(hits) != 1:
                    break
                axioms = {a.strip() for a in hits[0].split(",") if a.strip()}
                if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
                    break
                record["axioms"][q] = sorted(axioms)
            record["verified"] = len(record["axioms"]) == len(theorems)
            record["olean_sha256"] = sha256((dest / (name + ".olean")).read_bytes()).hexdigest()
        records.append(record)
        print(name, r.returncode, log, flush=True)
    out = {"evidence_commit": os.environ["GITHUB_SHA"], "version": version, "modules": records}
    (report / "receipt.json").write_text(json.dumps(out, indent=2) + "\n")
    if not all(m["verified"] for m in records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
