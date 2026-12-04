"""Compile the frozen statement and helper, then inspect actual Lean axiom reports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from build_run import build
from build_pratt import build as build_exact
from build_fermat import build as build_fermat


FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LOCK = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STATEMENT_BLOB = "0272067ceb5dbe22f40398c65439db9d639994f3"
NAMES = (
    "rejected_iff", "a_pos_iff_residual", "pow_le_fib", "twice_catalan_le_next",
    "catalan_monotone", "pow_le_catalan", "fib_index_le", "catalan_index_le",
    "a_zero_iff_certificate", "counterexample_of_certificate",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def output(command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(formal, results):
    packet = Path(__file__).resolve().parent
    require(output(["git", "rev-parse", "HEAD"], formal) == FORMAL, "formal-conjectures pin")
    require(hashlib.sha256((formal / "lake-manifest.json").read_bytes()).hexdigest() == LOCK,
            "dependency lock")
    require(output(["git", "rev-parse", "HEAD"], formal / ".lake/packages/mathlib") == MATHLIB,
            "Mathlib pin")
    compiler = output(["elan", "which", "lean"], formal)
    version = output([compiler, "--version"], formal)
    require("4.33.1" in version and COMPILER[:12] in version, "compiler pin")
    paths = output(["lake", "env", "printenv", "LEAN_PATH"], formal).split(os.pathsep)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(results)] + [str((formal / p).resolve()) for p in paths if p])

    source = (packet / "registered-statement.lean").read_bytes()
    require(hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() == STATEMENT_BLOB,
            "registered source blob")
    module = results / "OMAStatements" / "S_oeis_a154404.lean"
    module.parent.mkdir(exist_ok=True)
    module.write_bytes(source)
    helper = results / "ResidualCertificate.lean"
    shutil.copyfile(packet / helper.name, helper)
    require(hashlib.sha256(helper.read_bytes()).hexdigest() ==
            "3d834478c2c1df2637681bcdf3a3d1757b1982b81a2d1366509bfff5d4407fbb",
            "first checked helper changed")
    certificate = packet / "certificate-84946903395355.json"
    require(hashlib.sha256(certificate.read_bytes()).hexdigest() == "6ee7f2db62f91478dc6e70d21c228fca4cf2df73e94bdfe9afd53f63e72a07b9", "certificate hash")
    require(build(certificate) == (packet / "FourUpper.lean").read_text(), "generated proof differs")
    witnesses = packet / "witness-84946903395355.json"
    require(hashlib.sha256(witnesses.read_bytes()).hexdigest() == "08e1253932c71893339ee0fd803aafb3dc5c819866d6ada3e5705f83b651a923", "witness hash")
    require(build_exact(json.loads(witnesses.read_text())) == (packet / "FourExact.lean").read_text(),
            "generated Lucas proof differs")
    sample = 1427247692705959880439315947500961989719490561
    require(build_fermat(sample, 2) == (packet / "FermatRegression.lean").read_text(),
            "generated Fermat witness differs")
    modules = ("BoundedCount.lean", "FourUpper.lean", "PrattSteps.lean", "FourExact.lean",
               "FermatCertificate.lean", "FermatRegression.lean")
    for filename in modules:
        shutil.copyfile(packet / filename, results / filename)
    names = ["HouZengCertificate." + n for n in (*NAMES, "a_le_exception_card",
             "centralValue_eq", "catalanValue_eq", "row_covers")]
    names.append("HouZengRegression.count_le")
    names.extend(["HouZengPratt.pow_step", "HouZengPratt.chain_sound", "HouZengFour.count_ge",
                  "HouZengFour.count_eq"])
    names.extend("HouZengFour.prime" + str(w["p"]) for w in json.loads(witnesses.read_text())["representations"])
    names.extend("HouZengCertificate." + n for n in ("rejected_of_fermat", "rejected_of_fermat_chain",
                 "evidence_iff_rejected", "a_zero_iff_mixed_certificate", "counterexample_of_mixed_certificate"))
    names.extend(("HouZengFermatRegression.example_evidence", "HouZengFermatRegression.example_rejected"))
    audit = results / "Audit.lean"
    audit.write_text("import FourExact\nimport FermatRegression\n"
                     "example : OMA.S_oeis_a154404.a 84946903395355 = 4 := HouZengFour.count_eq\n"
                     "example : OMA.S_oeis_a154404.a 84946903395355 ≤ 4 := HouZengRegression.count_le\n" +
                     "".join(f"#print axioms {name}\n" for name in names))

    for label, args in (
        ("statement", ["-o", "OMAStatements/S_oeis_a154404.olean", "OMAStatements/S_oeis_a154404.lean"]),
        ("helper", ["-o", "ResidualCertificate.olean", helper.name]),
        ("bounded", ["-o", "BoundedCount.olean", "BoundedCount.lean"]),
        ("four_upper", ["-o", "FourUpper.olean", "FourUpper.lean"]),
        ("pratt", ["-o", "PrattSteps.olean", "PrattSteps.lean"]),
        ("exact", ["-o", "FourExact.olean", "FourExact.lean"]),
        ("fermat", ["-o", "FermatCertificate.olean", "FermatCertificate.lean"]),
        ("fermat_test", ["-o", "FermatRegression.olean", "FermatRegression.lean"]),
        ("audit", [audit.name]),
    ):
        cmd = [compiler, *args]
        result = subprocess.run(cmd, cwd=results, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=600)
        (results / f"{label}.log").write_bytes(result.stdout)
        print(result.stdout.decode("utf-8", "replace"), flush=True)
        require(result.returncode == 0, f"{label} failed with exit code {result.returncode}")
    log = (results / "audit.log").read_text()
    reports = {}
    for name in names:
        matches = re.findall(r"'" + re.escape(name) +
                             r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log)
        require(len(matches) == 1, f"ambiguous or missing axiom report for {name}")
        values = re.search(r"\[([^\]]*)\]", matches[0])
        axioms = sorted(x.strip() for x in values[1].split(",") if x.strip()) if values else []
        require(set(axioms) <= ALLOWED, f"unexpected axioms for {name}: {axioms}")
        reports[name] = axioms
    return {"status": "kernel_checked", "scope": "exact finite count and Fermat rejection",
            "checked_statement": "OMA.S_oeis_a154404.a 84946903395355 = 4",
            "fermat_residual": str(sample), "fermat_base": 2,
            "certificate_sha256": hashlib.sha256(certificate.read_bytes()).hexdigest(),
            "module_sha256": {f: hashlib.sha256((results / f).read_bytes()).hexdigest()
                              for f in modules},
            "root_established": False, "submitted": False, "official_checked": False,
            "toolchain": version, "formal_commit": FORMAL, "mathlib_commit": MATHLIB,
            "statement_git_blob": STATEMENT_BLOB,
            "helper_sha256": hashlib.sha256(helper.read_bytes()).hexdigest(), "axioms": reports}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    try:
        record = check(args.formal.resolve(), results)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        record = {"status": "failed", "error": str(error), "root_established": False,
                  "official_checked": False}
    (results / "result.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    return 0 if record["status"] == "kernel_checked" else 1


if __name__ == "__main__":
    sys.exit(main())
